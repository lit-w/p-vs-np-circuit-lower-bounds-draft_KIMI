/-!
# PvsNPDraft.lean — Formalized components of the P vs NP research draft

Standalone Lean 4 core file (tested with Lean v4.37.1, no Mathlib required).

Contents:
* Complete proof of prefix self-reduction: a decider for the prefix-answer languages
  recovers a witness from satisfiability (Lemma 1.2 and Theorem B's prefix mechanism).
* Exact characterization of avoidance of small circuit projections (Theorem 5.1).
* An explicit hypothesis structure for the conditional bridge
  `B-MCSP -> NP not in P/poly -> P != NP` (Theorem 4.4 / Section 8.2).

No statement here proves `P != NP` unconditionally. The interface structure's fields are
explicit hypotheses representing external theorems or the remaining open lemma.
-/

namespace PvsNPDraft

/-- Existence of a completion of `u` to a `target`-satisfying string of total length `n`. -/
def HasCompletion (n : Nat) (target : List Bool → Bool) (u : List Bool) : Prop :=
  ∃ suffix : List Bool, (u ++ suffix).length = n ∧ target (u ++ suffix) = true

/-- Query extension `u 0`; if impossible, extend with `u 1`. -/
def NextPrefix (O : List Bool → Bool) (u : List Bool) : List Bool :=
  u ++ [if O (u ++ [false]) then false else true]

/-- One self-reduction step preserves the existence of a satisfying completion. -/
theorem nextPrefix_preserves {n : Nat} {target : List Bool → Bool}
    {O : List Bool → Bool} {u : List Bool}
    (hlen : u.length < n)
    (hO : ∀ v : List Bool, v.length ≤ n →
      (O v = true ↔ HasCompletion n target v))
    (hcomp : HasCompletion n target u) :
    HasCompletion n target (NextPrefix O u) := by
  have hfalse_le : (u ++ [false]).length ≤ n := by simp; omega
  have htrue_le : (u ++ [true]).length ≤ n := by simp; omega
  by_cases hzero : O (u ++ [false]) = true
  · have hstep : NextPrefix O u = u ++ [false] := by
      simp [NextPrefix, hzero]
    rw [hstep]
    exact (hO (u ++ [false]) hfalse_le).mp hzero
  · have hstep : NextPrefix O u = u ++ [true] := by
      simp [NextPrefix, hzero]
    rw [hstep]
    obtain ⟨suffix, hsuflen, hsufval⟩ := hcomp
    cases suffix with
    | nil =>
        simp at hsuflen
        omega
    | cons b rest =>
        have hlen_b : ((u ++ [b]) ++ rest).length = n := by
          simpa [List.append_assoc] using hsuflen
        have hval_b : target ((u ++ [b]) ++ rest) = true := by
          simpa [List.append_assoc] using hsufval
        have hb_ne_false : b ≠ false := by
          intro hb
          subst hb
          have hc : HasCompletion n target (u ++ [false]) :=
            ⟨rest, hlen_b, hval_b⟩
          have hOz := (hO (u ++ [false]) hfalse_le).mpr hc
          exact hzero hOz
        have hb_true : b = true := by
          cases b with
          | false => exact (hb_ne_false rfl).elim
          | true => rfl
        exact (⟨rest, by simpa [hb_true, List.append_assoc] using hlen_b,
                     by simpa [hb_true, List.append_assoc] using hval_b⟩ : HasCompletion n target (u ++ [true]))

/-- Iterated self-reduction from a starting prefix. -/
def recover (O : List Bool → Bool) : Nat → List Bool → List Bool
  | 0, u => u
  | k + 1, u => recover O k (NextPrefix O u)

/-- Exact length after `k` extensions. -/
theorem recover_length (O : List Bool → Bool) :
    ∀ (k : Nat) (u : List Bool), (recover O k u).length = u.length + k := by
  intro k
  induction k with
  | zero => intro u; simp [recover]
  | succ k ih =>
      intro u
      simp only [recover, ih, NextPrefix, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Iterated compatibility preservation. -/
theorem recover_preserves {n : Nat} {target : List Bool → Bool}
    {O : List Bool → Bool}
    (k : Nat) (u : List Bool)
    (hbound : u.length + k ≤ n)
    (hO : ∀ v : List Bool, v.length ≤ n →
      (O v = true ↔ HasCompletion n target v))
    (hcomp : HasCompletion n target u) :
    HasCompletion n target (recover O k u) := by
  induction k generalizing u with
  | zero =>
      simpa [recover] using hcomp
  | succ k ih =>
      have hulen : u.length < n := by omega
      have hnext := nextPrefix_preserves hulen hO hcomp
      have hbound_next : (NextPrefix O u).length + k ≤ n := by
        have hlen := recover_length O 1 u
        simp [recover, NextPrefix] at hlen ⊢
        omega
      exact ih (NextPrefix O u) hbound_next hnext

/-- Complete self-reduction correctness: satisfiability implies the recovered string satisfies target. -/
theorem selfReduction_finds_witness
    (n : Nat) (target : List Bool → Bool)
    (O : List Bool → Bool)
    (hO : ∀ v : List Bool, v.length ≤ n →
      (O v = true ↔ HasCompletion n target v))
    (hsat : HasCompletion n target []) :
    target (recover O n []) = true := by
  have hresult := recover_preserves (target := target) (O := O) n [] (by simp) hO hsat
  have hlen : (recover O n []).length = n := by
    simpa using recover_length O n []
  obtain ⟨suffix, hsuflen, hsufval⟩ := hresult
  have hsufzero : suffix.length = 0 := by
    simp only [List.length_append] at hsuflen
    rw [hlen] at hsuflen
    omega
  have hsufnil : suffix = [] := List.length_eq_zero_iff.mp hsufzero
  subst hsufnil
  simpa using hsufval

/-!
## Projection avoidance (draft Section 5.1)

Let circuit truth tables be functions `Fin m → Bool` or general input types `α`.
To keep this file standalone and concise, circuits are represented by their output truth
tables on a finite coordinate list `X`, and two circuits with the same projection are
identified at the level of projected behavior.
-/

/-- Extract values of a truth table at coordinates `X` (bounded lookup; indices are Nat offsets). -/
def project (table : Nat → Bool) (coords : List Nat) : List Bool :=
  coords.map table

/-- Projections produced by a finite collection of circuit functions. -/
def projectionList (tables : List (Nat → Bool)) (coords : List Nat) : List (List Bool) :=
  tables.map (fun f => project f coords)

/-- The exact avoidance condition: the partial assignment `b` is not produced by any projected circuit. -/
theorem exists_avoiding_extension_iff
    (tables : List (Nat → Bool)) (coords : List Nat) :
    (∃ b : List Bool, b ∉ projectionList tables coords) ↔
      ∃ b : List Bool, ∀ f ∈ tables, project f coords ≠ b := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro f hf hproj
    apply hb
    exact List.mem_map.mpr ⟨f, hf, hproj⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    intro hmem
    obtain ⟨f, hf, hproj⟩ := List.mem_map.mp hmem
    exact hb f hf hproj

/-!
## Explicit hypothesis bridge for the final implication

`MCSPSparseLowerBound`, `NPNotInPPoly`, and `PEqNP` are abstract propositions. The structure
fields `hardness_magnification` and `peqnp_inconsistent` are hypotheses corresponding to
the external sparse magnification theorem and the elementary inclusion P ⊆ P/poly.
-/

structure Bridge where
  MCSPSparseLowerBound : Prop
  NPNotInPPoly : Prop
  PEqNP : Prop
  hardness_magnification : MCSPSparseLowerBound → NPNotInPPoly
  peqnp_rules_out_np_outside_ppoly : PEqNP → ¬ NPNotInPPoly

/-- Conditional closure: B-MCSP together with the external bridge fields implies P ≠ NP. -/
theorem bmcsp_bridge_conditional (B : Bridge) :
    B.MCSPSparseLowerBound → ¬ B.PEqNP := by
  intro hBMCSP hPEqNP
  have hOut : B.NPNotInPPoly := B.hardness_magnification hBMCSP
  exact B.peqnp_rules_out_np_outside_ppoly hPEqNP hOut

#print axioms selfReduction_finds_witness
#print axioms exists_avoiding_extension_iff
#print axioms bmcsp_bridge_conditional

end PvsNPDraft
