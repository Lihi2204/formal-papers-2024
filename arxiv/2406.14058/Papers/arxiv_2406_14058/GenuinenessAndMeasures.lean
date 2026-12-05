module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2406_14058.GeneralIrreducibility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Koshkin's Reducible Triad, Functional Dependency Keys, and Herzberger's Large Tetrad

This module formalizes the concrete genuineness examples, database keys, and large-relation bounds
from Section 9 of Sergiy Koshkin's *"Is Peirce's reduction thesis gerrymandered?"*
(`arXiv:2406.14058v1`):

1. **Koshkin's reducible triad on `ℝ` and endnote 25 sign correction (`koshkinReducibleTriad`,
   `koshkin_endnote25_erratum_counterexample`, `koshkin_endnote25_erratum_repair`)**: the
   triadic relation `(x ≥ 0 ∧ z² ≤ 1) ∨ (y² + z² ≤ 1)` on `ℝ` is neither multiplicatively nor
   additively degenerate, yet is generally reducible to monads and dyads via
   `∃ t, ¬(P(x) ∧ ¬ I_2(y, t)) ∧ (t² + z² ≤ 1)` with `P(x) := (x < 0)` (correcting the sign
   reversal `P(x) := (x ≥ 0)` in endnote 25).
2. **Functional dependency keys (`IsKey`, `isKey_pluridentity`)**: database keys in which a
   single coordinate uniquely determines all others, holding at every place of every pluridentity
   `I_n`.
3. **Herzberger's non-degenerate tetrad on a 3-element domain (`herzbergerTetrad`)**: a
   `4`-tuple tetrad on `Fin 3` that is large (`4 > 3`), multiplicatively non-degenerate, not
   representable as a bond of two triads on `Fin 3`, yet representable as a bond of four triads.

## Main declarations

- `Papers.arxiv_2406_14058.koshkinReducibleTriad`: Koshkin's non-degenerate yet generally
  reducible triad on `ℝ`.
- `Papers.arxiv_2406_14058.koshkin_endnote25_erratum_counterexample`,
  `Papers.arxiv_2406_14058.koshkin_endnote25_erratum_repair`: endnote 25 counterexample and
  repaired formula on `ℝ`.
- `Papers.arxiv_2406_14058.IsKey`, `Papers.arxiv_2406_14058.isKey_pluridentity`: functional
  dependency keys.
- `Papers.arxiv_2406_14058.herzbergerTetrad`: Herzberger's non-degenerate tetrad on `Fin 3`,
  its two-triad impossibility, and its four-triad bonding decomposition.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 9 (`\label{gen}`, Figure `\ref{Delta}` b, endnote 25):
    `koshkinReducibleTriad`, `not_isDegenerate_koshkinReducibleTriad`,
    `not_isAdditivelyDegenerate_koshkinReducibleTriad`,
    `isGenerallyReducibleTo_two_koshkinReducibleTriad`,
    `koshkin_endnote25_erratum_counterexample`, `koshkin_endnote25_erratum_repair`, `IsKey`,
    `isKey_pluridentity`, `herzbergerTetrad`, `not_isSmallRelation_herzbergerTetrad`,
    `not_isDegenerate_herzbergerTetrad`, `not_two_triad_bond_herzbergerTetrad`,
    `four_triad_bond_herzbergerTetrad`.

## Formalization Notes

- Section 9, endnote 25 (`arXiv:2406.14058v1`): defines $P(x) := (x \ge 0)$ in
  $\exists t\,[\neg(P(x) \land Q(y, t)) \land R(t, z)]$ with $Q := \neg I_2$ and
  $R(t, z) := (t^2 + z^2 \le 1)$ to represent $(x \ge 0 \land z^2 \le 1) \lor (y^2 + z^2 \le 1)$,
  which fails at $(-1, 2, 0)$ and $(1, 2, 0)$; replacing $P(x) := (x \ge 0)$ with
  $P(x) := (x < 0)$ repairs the equivalence (`koshkin_endnote25_erratum_counterexample`,
  `koshkin_endnote25_erratum_repair`).
-/

@[expose] public section

namespace Papers.arxiv_2406_14058

universe u

/-! ### Koshkin's reducible triad on `ℝ` and endnote 25 sign correction -/

/-- Koshkin's reducible triad on `ℝ`:
`R(x, y, z) ↔ (x ≥ 0 ∧ z² ≤ 1) ∨ (y² + z² ≤ 1)`. -/
def koshkinReducibleTriad (v : Fin 3 → ℝ) : Prop :=
  (0 ≤ v 0 ∧ (v 2) ^ 2 ≤ 1) ∨ ((v 1) ^ 2 + (v 2) ^ 2 ≤ 1)

/-- `koshkinReducibleTriad` is not multiplicatively degenerate. -/
theorem not_isDegenerate_koshkinReducibleTriad : ¬ IsDegenerate koshkinReducibleTriad := by
  rintro ⟨bp, P, Q, hPQ⟩
  have hA : koshkinReducibleTriad ![0, 2, 0] := Or.inl ⟨by norm_num, by norm_num⟩
  have hB : koshkinReducibleTriad ![-1, 0, 0] := Or.inr (by norm_num)
  have hD : koshkinReducibleTriad ![0, 2, 1] := Or.inl ⟨by norm_num, by norm_num⟩
  have hF : koshkinReducibleTriad ![-1, 1, 0] := Or.inr (by norm_num)
  have hnot1 : ¬ koshkinReducibleTriad ![-1, 2, 0] := by
    simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hnot2 : ¬ koshkinReducibleTriad ![-1, 1, 1] := by
    simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  classical
  let mix1 : Fin 3 → ℝ := fun k ↦ if k ∈ bp.left then ![-1, 0, 0] k else ![0, 2, 0] k
  let mix2 : Fin 3 → ℝ := fun k ↦ if k ∈ bp.left then ![-1, 1, 0] k else ![0, 2, 1] k
  have hmix1 : koshkinReducibleTriad mix1 := by
    rw [hPQ]
    refine ⟨?_, ?_⟩
    · have h := ((hPQ ![-1, 0, 0]).mp hB).1
      convert h using 1; ext i; simp [mix1, i.2]
    · have h := ((hPQ ![0, 2, 0]).mp hA).2
      convert h using 1; ext j
      have hj : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
      simp [mix1, hj]
  have hmix2 : koshkinReducibleTriad mix2 := by
    rw [hPQ]
    refine ⟨?_, ?_⟩
    · have h := ((hPQ ![-1, 1, 0]).mp hF).1
      convert h using 1; ext i; simp [mix2, i.2]
    · have h := ((hPQ ![0, 2, 1]).mp hD).2
      convert h using 1; ext j
      have hj : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
      simp [mix2, hj]
  rcases em ((0 : Fin 3) ∈ bp.left) with h0 | h0 <;>
    rcases em ((1 : Fin 3) ∈ bp.left) with h1 | h1 <;>
    rcases em ((2 : Fin 3) ∈ bp.left) with h2 | h2
  · obtain ⟨j, hj⟩ := bp.right_nonempty
    fin_cases j <;> have hj' := Finset.disjoint_right.mp bp.disjoint hj <;> contradiction
  · have heq : mix2 = ![-1, 1, 1] := by
      ext k; fin_cases k <;> simp [mix2, h0, h1, h2]
    exact hnot2 (heq ▸ hmix2)
  · have heq : mix1 = ![-1, 2, 0] := by
      ext k; fin_cases k <;> simp [mix1, h0, h1, h2]
    exact hnot1 (heq ▸ hmix1)
  · have heq : mix1 = ![-1, 2, 0] := by
      ext k; fin_cases k <;> simp [mix1, h0, h1, h2]
    exact hnot1 (heq ▸ hmix1)
  · let mix3 : Fin 3 → ℝ := fun k ↦ if k ∈ bp.left then ![0, 2, 0] k else ![-1, 0, 0] k
    have hmix3 : koshkinReducibleTriad mix3 := by
      rw [hPQ]
      refine ⟨?_, ?_⟩
      · have h := ((hPQ ![0, 2, 0]).mp hA).1
        convert h using 1; ext i; simp [mix3, i.2]
      · have h := ((hPQ ![-1, 0, 0]).mp hB).2
        convert h using 1; ext j
        have hj : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
        simp [mix3, hj]
    have heq : mix3 = ![-1, 2, 0] := by
      ext k; fin_cases k <;> simp [mix3, h0, h1, h2]
    exact hnot1 (heq ▸ hmix3)
  · let mix3 : Fin 3 → ℝ := fun k ↦ if k ∈ bp.left then ![0, 2, 0] k else ![-1, 0, 0] k
    have hmix3 : koshkinReducibleTriad mix3 := by
      rw [hPQ]
      refine ⟨?_, ?_⟩
      · have h := ((hPQ ![0, 2, 0]).mp hA).1
        convert h using 1; ext i; simp [mix3, i.2]
      · have h := ((hPQ ![-1, 0, 0]).mp hB).2
        convert h using 1; ext j
        have hj : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
        simp [mix3, hj]
    have heq : mix3 = ![-1, 2, 0] := by
      ext k; fin_cases k <;> simp [mix3, h0, h1, h2]
    exact hnot1 (heq ▸ hmix3)
  · let mix4 : Fin 3 → ℝ := fun k ↦ if k ∈ bp.left then ![0, 2, 1] k else ![-1, 1, 0] k
    have hmix4 : koshkinReducibleTriad mix4 := by
      rw [hPQ]
      refine ⟨?_, ?_⟩
      · have h := ((hPQ ![0, 2, 1]).mp hD).1
        convert h using 1; ext i; simp [mix4, i.2]
      · have h := ((hPQ ![-1, 1, 0]).mp hF).2
        convert h using 1; ext j
        have hj : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
        simp [mix4, hj]
    have heq : mix4 = ![-1, 1, 1] := by
      ext k; fin_cases k <;> simp [mix4, h0, h1, h2]
    exact hnot2 (heq ▸ hmix4)
  · obtain ⟨i, hi⟩ := bp.left_nonempty
    fin_cases i <;> contradiction

/-- `koshkinReducibleTriad` is not additively degenerate. -/
theorem not_isAdditivelyDegenerate_koshkinReducibleTriad :
    ¬ IsAdditivelyDegenerate koshkinReducibleTriad := by
  rintro ⟨bp, P, Q, hPQ⟩
  have hnot0 : ¬ koshkinReducibleTriad ![-1, 2, 0] := by
    simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hnotP : ¬ P (fun i : bp.left ↦ ![-1, 2, 0] i.1) :=
    fun hP ↦ hnot0 ((hPQ ![-1, 2, 0]).mpr (Or.inl hP))
  have hnotQ : ¬ Q (fun j : bp.right ↦ ![-1, 2, 0] j.1) :=
    fun hQ ↦ hnot0 ((hPQ ![-1, 2, 0]).mpr (Or.inr hQ))
  have hA : koshkinReducibleTriad ![0, 2, 0] := Or.inl ⟨by norm_num, by norm_num⟩
  have hB : koshkinReducibleTriad ![-1, 0, 0] := Or.inr (by norm_num)
  rcases em ((0 : Fin 3) ∈ bp.left) with h0 | h0 <;>
    rcases em ((1 : Fin 3) ∈ bp.left) with h1 | h1 <;>
    rcases em ((2 : Fin 3) ∈ bp.left) with h2 | h2
  · obtain ⟨j, hj⟩ := bp.right_nonempty
    fin_cases j <;> have hj' := Finset.disjoint_right.mp bp.disjoint hj <;> contradiction
  · rcases (hPQ ![0, 2, 0]).mp hA with hP | hQ
    · have h022 : koshkinReducibleTriad ![0, 2, 2] := by
        rw [hPQ]; refine Or.inl ?_; convert hP using 1; ext ⟨i, hi⟩
        fin_cases i <;> try rfl
        exact False.elim (h2 hi)
      simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h022
      norm_num at h022
    · apply hnotQ
      convert hQ using 1; ext ⟨j, hj'⟩; have hj := Finset.disjoint_right.mp bp.disjoint hj'
      fin_cases j <;> first | rfl | exact False.elim (hj h0)
  · rcases (hPQ ![-1, 0, 0]).mp hB with hP | hQ
    · apply hnotP
      convert hP using 1; ext ⟨i, hi⟩
      fin_cases i <;> try rfl
      exact False.elim (h1 hi)
    · have h102 : koshkinReducibleTriad ![-1, 0, 2] := by
        rw [hPQ]; refine Or.inr ?_; convert hQ using 1; ext ⟨j, hj'⟩
        have hj := Finset.disjoint_right.mp bp.disjoint hj'
        fin_cases j <;> first | rfl | exact False.elim (hj h2)
      simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h102
      norm_num at h102
  · rcases (hPQ ![0, 2, 0]).mp hA with hP | hQ
    · have h022 : koshkinReducibleTriad ![0, 2, 2] := by
        rw [hPQ]; refine Or.inl ?_; convert hP using 1; ext ⟨i, hi⟩
        fin_cases i <;> first | rfl | exact False.elim (h2 hi)
      simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h022
      norm_num at h022
    · apply hnotQ
      convert hQ using 1; ext ⟨j, hj'⟩; have hj := Finset.disjoint_right.mp bp.disjoint hj'
      fin_cases j <;> try rfl
      exact False.elim (hj h0)
  · rcases (hPQ ![0, 2, 0]).mp hA with hP | hQ
    · apply hnotP
      convert hP using 1; ext ⟨i, hi⟩
      fin_cases i <;> try rfl
      exact False.elim (h0 hi)
    · have h022 : koshkinReducibleTriad ![0, 2, 2] := by
        rw [hPQ]; refine Or.inr ?_; convert hQ using 1; ext ⟨j, hj'⟩
        have hj := Finset.disjoint_right.mp bp.disjoint hj'
        fin_cases j <;> first | rfl | exact False.elim (hj h2)
      simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h022
      norm_num at h022
  · rcases (hPQ ![-1, 0, 0]).mp hB with hP | hQ
    · have h102 : koshkinReducibleTriad ![-1, 0, 2] := by
        rw [hPQ]; refine Or.inl ?_; convert hP using 1; ext ⟨i, hi⟩
        fin_cases i <;> first | rfl | exact False.elim (h2 hi)
      simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h102
      norm_num at h102
    · apply hnotQ
      convert hQ using 1; ext ⟨j, hj'⟩; have hj := Finset.disjoint_right.mp bp.disjoint hj'
      fin_cases j <;> try rfl
      exact False.elim (hj h1)
  · rcases (hPQ ![0, 2, 0]).mp hA with hP | hQ
    · apply hnotP
      convert hP using 1; ext ⟨i, hi⟩
      fin_cases i <;> first | rfl | exact False.elim (h0 hi)
    · have h022 : koshkinReducibleTriad ![0, 2, 2] := by
        rw [hPQ]; refine Or.inr ?_; convert hQ using 1; ext ⟨j, hj'⟩
        have hj := Finset.disjoint_right.mp bp.disjoint hj'
        fin_cases j <;> try rfl
        exact False.elim (hj h2)
      simp only [koshkinReducibleTriad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two] at h022
      norm_num at h022
  · obtain ⟨i, hi⟩ := bp.left_nonempty
    fin_cases i <;> contradiction

private theorem singleton_inj_gm {m : ℕ} (u : Fin m) : Function.Injective (![u] : Fin 1 → Fin m) :=
  fun a b _ ↦ Subsingleton.elim a b

private theorem pair_inj_gm {m : ℕ} {u₁ u₂ : Fin m} (hne : u₁ ≠ u₂) :
    Function.Injective (![u₁, u₂] : Fin 2 → Fin m) := by
  intro a b h
  fin_cases a <;> fin_cases b <;>
    (first | rfl | exact False.elim (hne h) | exact False.elim (hne h.symm))

private def koshkinRepairFormula : ExplicatedFOL ℝ 3 :=
  let PAtom : ExplicatedFOL ℝ 4 :=
    ExplicatedFOL.atom (fun u : Fin 1 → ℝ ↦ u 0 < 0) ![1] (singleton_inj_gm 1)
  let QAtom : ExplicatedFOL ℝ 4 :=
    ExplicatedFOL.not
      (ExplicatedFOL.atom (pluridentity ℝ 2) ![2, 0] (pair_inj_gm (by decide)))
  let RAtom : ExplicatedFOL ℝ 4 :=
    ExplicatedFOL.atom (fun u : Fin 2 → ℝ ↦ (u 0) ^ 2 + (u 1) ^ 2 ≤ 1) ![0, 3]
      (pair_inj_gm (by decide))
  ExplicatedFOL.exists_
    (ExplicatedFOL.and (ExplicatedFOL.not (ExplicatedFOL.and PAtom QAtom)) RAtom)

private theorem eval_koshkinRepairFormula (v : Fin 3 → ℝ) :
    koshkinRepairFormula.eval v ↔ koshkinReducibleTriad v := by
  dsimp only [koshkinRepairFormula, koshkinReducibleTriad]
  simp only [ExplicatedFOL.eval_exists, ExplicatedFOL.eval_and, ExplicatedFOL.eval_not,
    ExplicatedFOL.eval_atom]
  have hex : (∃ t : ℝ,
      ¬ (Fin.cons (α := fun _ ↦ ℝ) t v (![1] 0) < 0 ∧
        ¬ pluridentity ℝ 2 (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) t v (![2, 0] i))) ∧
      (Fin.cons (α := fun _ ↦ ℝ) t v (![0, 3] 0)) ^ 2 +
        (Fin.cons (α := fun _ ↦ ℝ) t v (![0, 3] 1)) ^ 2 ≤ 1) ↔
      ∃ t : ℝ, ¬ (v 0 < 0 ∧ ¬ (v 1 = t)) ∧ t ^ 2 + v 2 ^ 2 ≤ 1 := by
    refine exists_congr fun t ↦ ?_
    have hP : (Fin.cons (α := fun _ ↦ ℝ) t v (![1] 0) < 0) ↔ (v 0 < 0) := Iff.rfl
    have hQ : pluridentity ℝ 2 (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) t v (![2, 0] i)) ↔
        (v 1 = t) := by
      have hvec : (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) t v (![2, 0] i)) = ![v 1, t] := by
        ext i; fin_cases i <;> rfl
      rw [hvec, pluridentity_two_iff]
    have hR : ((Fin.cons (α := fun _ ↦ ℝ) t v (![0, 3] 0)) ^ 2 +
        (Fin.cons (α := fun _ ↦ ℝ) t v (![0, 3] 1)) ^ 2 ≤ 1) ↔
        (t ^ 2 + v 2 ^ 2 ≤ 1) := Iff.rfl
    rw [hP, hQ, hR]
  rw [hex]
  constructor
  · rintro ⟨t, hPQ, ht⟩
    by_cases hx : 0 ≤ v 0
    · left
      refine ⟨hx, ?_⟩
      have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    · right
      have hlt : v 0 < 0 := lt_of_not_ge hx
      have hyt : v 1 = t := by
        by_contra hne
        exact hPQ ⟨hlt, hne⟩
      rwa [hyt]
  · rintro (⟨hx, hz⟩ | hyz)
    · refine ⟨0, ?_, ?_⟩
      · rintro ⟨hlt, _⟩
        linarith
      · linarith [sq_nonneg (0 : ℝ)]
    · exact ⟨v 1, fun ⟨_, hne⟩ ↦ hne rfl, hyz⟩

/-- **General reducibility of `koshkinReducibleTriad` to monads and dyads**:
`koshkinReducibleTriad` is represented by `∃ t, ¬(P(x) ∧ ¬ I_2(y, t)) ∧ R(t, z)` with
`P(x) := (x < 0)` and `R(t, z) := (t² + z² ≤ 1)`. -/
theorem isGenerallyReducibleTo_two_koshkinReducibleTriad :
    IsGenerallyReducibleTo koshkinReducibleTriad 2 := by
  refine ⟨koshkinRepairFormula, ⟨?_, ?_⟩, ?_,
    funext fun v ↦ propext (eval_koshkinRepairFormula v)⟩
  · dsimp only [koshkinRepairFormula]
    simp only [ExplicatedFOL.isBoundExplicated_exists, ExplicatedFOL.isBoundExplicated_and,
      ExplicatedFOL.isBoundExplicated_not, ExplicatedFOL.isBoundExplicated_atom,
      ExplicatedFOL.varOcc_and, ExplicatedFOL.varOcc_not, ExplicatedFOL.varOcc_atom]
    decide
  · intro v
    fin_cases v <;>
      (dsimp only [koshkinRepairFormula]
       simp only [ExplicatedFOL.varOcc_exists, ExplicatedFOL.varOcc_and,
         ExplicatedFOL.varOcc_not, ExplicatedFOL.varOcc_atom]
       decide)
  · dsimp only [koshkinRepairFormula]
    simp only [ExplicatedFOL.maxArity_exists, ExplicatedFOL.maxArity_and,
      ExplicatedFOL.maxArity_not, ExplicatedFOL.maxArity_atom]
    decide

/-- **Counterexample to the positive-halfline sign choice**: with `P(x) := (x ≥ 0)` in
`∃ t, ¬(P(x) ∧ ¬ I_2(y, t)) ∧ (t² + z² ≤ 1)`, the formula disagrees with
`(x ≥ 0 ∧ z² ≤ 1) ∨ (y² + z² ≤ 1)` at both `(-1, 2, 0)` and `(1, 2, 0)`. -/
theorem koshkin_endnote25_erratum_counterexample :
    (∃ t : ℝ, ¬ ((0 ≤ (-1 : ℝ)) ∧ ¬ pluridentity ℝ 2 ![2, t]) ∧ (t ^ 2 + (0 : ℝ) ^ 2 ≤ 1)) ∧
    ¬ koshkinReducibleTriad ![-1, 2, 0] ∧
    ¬ (∃ t : ℝ, ¬ ((0 ≤ (1 : ℝ)) ∧ ¬ pluridentity ℝ 2 ![2, t]) ∧ (t ^ 2 + (0 : ℝ) ^ 2 ≤ 1)) ∧
    koshkinReducibleTriad ![1, 2, 0] := by
  simp only [pluridentity_two_iff, koshkinReducibleTriad, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨⟨0, by norm_num, by norm_num⟩, by norm_num, ?_, Or.inl ⟨by norm_num, by norm_num⟩⟩
  rintro ⟨t, h1, h2⟩
  apply h1
  refine ⟨by norm_num, fun h2t ↦ ?_⟩
  subst h2t
  norm_num at h2

/-- **Repaired dyadic equivalence on `ℝ³`**: using `P(x) := (x < 0)` makes
`∃ t, ¬(P(x) ∧ ¬ I_2(y, t)) ∧ (t² + z² ≤ 1)` equivalent to `(x ≥ 0 ∧ z² ≤ 1) ∨ (y² + z² ≤ 1)` for
all `(x, y, z) ∈ ℝ³`. -/
theorem koshkin_endnote25_erratum_repair (x y z : ℝ) :
    (∃ t : ℝ, ¬ ((x < 0) ∧ ¬ pluridentity ℝ 2 ![y, t]) ∧ (t ^ 2 + z ^ 2 ≤ 1)) ↔
      koshkinReducibleTriad ![x, y, z] := by
  rw [← eval_koshkinRepairFormula ![x, y, z]]
  dsimp only [koshkinRepairFormula]
  simp only [ExplicatedFOL.eval_exists, ExplicatedFOL.eval_and, ExplicatedFOL.eval_not,
    ExplicatedFOL.eval_atom]
  refine exists_congr fun t ↦ ?_
  have hQ : pluridentity ℝ 2 ![y, t] =
      pluridentity ℝ 2 (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) t ![x, y, z] (![2, 0] i)) := by
    congr 1; ext i; fin_cases i <;> rfl
  rw [hQ]
  rfl

/-! ### Database functional dependency keys -/

/-- Coordinate `i : Fin n` is a *key* of `R : Relation D n` if its value uniquely determines the
entire tuple in `R`. -/
def IsKey {D : Type u} {n : ℕ} (R : Relation D n) (i : Fin n) : Prop :=
  ∀ x y : Fin n → D, R x → R y → x i = y i → x = y

/-- Every relatum of every pluridentity `I_n` is a key. -/
theorem isKey_pluridentity (D : Type u) (n : ℕ) (i : Fin n) :
    IsKey (pluridentity D n) i := by
  intro x y hx hy hxy
  ext j
  rw [hx j i, hy j i, hxy]

/-! ### Herzberger's non-degenerate tetrad on a 3-element domain -/

/-- The four codewords of Herzberger's non-degenerate tetrad on `Fin 3`:
`(0,0,0,0), (1,1,1,0), (2,2,0,1), (0,1,2,2)`, in which every pair of coordinates takes `4`
distinct values. -/
def herzbergerCodeword : Fin 4 → (Fin 4 → Fin 3)
  | 0 => ![0, 0, 0, 0]
  | 1 => ![1, 1, 1, 0]
  | 2 => ![2, 2, 0, 1]
  | 3 => ![0, 1, 2, 2]

/-- Herzberger's tetrad on `Fin 3`: a `4`-tuple tetrad on a `3`-element domain that is large
(`4 > 3`), non-degenerate, not a bond of two triads on `Fin 3`, yet a bond of four triads. -/
def herzbergerTetrad : Relation (Fin 3) 4 :=
  fun x ↦ ∃ r : Fin 4, x = herzbergerCodeword r

theorem herzbergerCodeword_pair_inj {i j : Fin 4} (hij : i ≠ j) {r₁ r₂ : Fin 4}
    (hi : herzbergerCodeword r₁ i = herzbergerCodeword r₂ i)
    (hj : herzbergerCodeword r₁ j = herzbergerCodeword r₂ j) :
    r₁ = r₂ := by
  fin_cases i <;> fin_cases j <;> fin_cases r₁ <;> fin_cases r₂ <;>
    simp_all [herzbergerCodeword]

/-- `herzbergerTetrad` is a large relation (`4 > 3`). -/
theorem not_isSmallRelation_herzbergerTetrad : ¬ IsSmallRelation herzbergerTetrad := by
  classical
  rw [isSmallRelation_def, Cardinal.le_def]
  rintro ⟨f⟩
  have hcard : Fintype.card {x : Fin 4 → Fin 3 // herzbergerTetrad x} ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective f f.injective
  have hge4 : 4 ≤ Fintype.card {x : Fin 4 → Fin 3 // herzbergerTetrad x} := by
    let g : Fin 4 → {x : Fin 4 → Fin 3 // herzbergerTetrad x} :=
      fun r ↦ ⟨herzbergerCodeword r, r, rfl⟩
    have hginj : Function.Injective g := by
      intro r₁ r₂ h
      have heq : herzbergerCodeword r₁ = herzbergerCodeword r₂ := congrArg Subtype.val h
      exact herzbergerCodeword_pair_inj (by decide : (0 : Fin 4) ≠ 1)
        (congrFun heq 0) (congrFun heq 1)
    simpa using Fintype.card_le_of_injective g hginj
  simp at hcard
  omega

/-- `herzbergerTetrad` is multiplicatively non-degenerate. -/
theorem not_isDegenerate_herzbergerTetrad : ¬ IsDegenerate herzbergerTetrad := by
  rintro ⟨bp, P, Q, hPQ⟩
  have hP : ∀ r : Fin 4, P (fun i : bp.left ↦ herzbergerCodeword r i.1) :=
    fun r ↦ ((hPQ (herzbergerCodeword r)).mp ⟨r, rfl⟩).1
  have hQ : ∀ r : Fin 4, Q (fun j : bp.right ↦ herzbergerCodeword r j.1) :=
    fun r ↦ ((hPQ (herzbergerCodeword r)).mp ⟨r, rfl⟩).2
  by_cases hL2 : 2 ≤ bp.left.card
  · obtain ⟨i₁, hi₁, i₂, hi₂, hine⟩ := Finset.one_lt_card.mp hL2
    by_cases hR2 : 2 ≤ bp.right.card
    · obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hR2
      have hj₁' := Finset.disjoint_right.mp bp.disjoint hj₁
      have hj₂' := Finset.disjoint_right.mp bp.disjoint hj₂
      classical
      let mix : Fin 4 × Fin 4 → {x : Fin 4 → Fin 3 // herzbergerTetrad x} := fun p ↦
        ⟨fun k ↦ if k ∈ bp.left then herzbergerCodeword p.1 k else herzbergerCodeword p.2 k,
          (hPQ _).mpr ⟨by convert hP p.1 using 1; ext i; simp [i.2],
            by convert hQ p.2 using 1; ext j
               have hj := Finset.disjoint_right.mp bp.disjoint j.2; simp [hj]⟩⟩
      have hmix_inj : Function.Injective mix := by
        intro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h
        have heq := congrArg Subtype.val h
        have hr : r₁ = r₂ := by
          apply herzbergerCodeword_pair_inj hine
          · have h1 := congrFun heq i₁; simp only [mix, hi₁, ↓reduceIte] at h1; exact h1
          · have h2 := congrFun heq i₂; simp only [mix, hi₂, ↓reduceIte] at h2; exact h2
        have hs : s₁ = s₂ := by
          apply herzbergerCodeword_pair_inj hjne
          · have h1 := congrFun heq j₁; simp only [mix, hj₁', ↓reduceIte] at h1; exact h1
          · have h2 := congrFun heq j₂; simp only [mix, hj₂', ↓reduceIte] at h2; exact h2
        exact Prod.ext hr hs
      have hcard_le : Fintype.card (Fin 4 × Fin 4) ≤
          Fintype.card {x : Fin 4 → Fin 3 // herzbergerTetrad x} :=
        Fintype.card_le_of_injective mix hmix_inj
      have hcard_ge : Fintype.card {x : Fin 4 → Fin 3 // herzbergerTetrad x} ≤ 4 := by
        let proj : {x : Fin 4 → Fin 3 // herzbergerTetrad x} → Fin 4 := fun u ↦ Classical.choose u.2
        have hproj_inj : Function.Injective proj := by
          intro u v h
          dsimp only [proj] at h
          apply Subtype.ext
          rw [Classical.choose_spec u.2, Classical.choose_spec v.2, h]
        simpa using Fintype.card_le_of_injective proj hproj_inj
      simp at hcard_le
      omega
    · obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
      have hj₀' := Finset.disjoint_right.mp bp.disjoint hj₀
      have hex_diff : ∃ r₁ r₂ : Fin 4, herzbergerCodeword r₁ j₀ ≠ herzbergerCodeword r₂ j₀ := by
        fin_cases j₀ <;> first | exact ⟨0, 1, by decide⟩ | exact ⟨0, 2, by decide⟩
      obtain ⟨r₁, r₂, hrdiff⟩ := hex_diff
      classical
      let z : Fin 4 → Fin 3 :=
        fun k ↦ if k ∈ bp.left then herzbergerCodeword r₁ k else herzbergerCodeword r₂ k
      have hz : herzbergerTetrad z := by
        rw [hPQ]
        refine ⟨?_, ?_⟩
        · convert hP r₁ using 1; ext i; simp [z, i.2]
        · convert hQ r₂ using 1; ext j
          have hj := Finset.disjoint_right.mp bp.disjoint j.2; simp [z, hj]
      obtain ⟨r₃, hr₃⟩ := hz
      have hr31 : r₃ = r₁ := by
        apply herzbergerCodeword_pair_inj hine
        · have h1 := congrFun hr₃ i₁; simp only [z, hi₁, ↓reduceIte] at h1; exact h1.symm
        · have h2 := congrFun hr₃ i₂; simp only [z, hi₂, ↓reduceIte] at h2; exact h2.symm
      subst hr31
      have h0 := congrFun hr₃ j₀
      simp only [z, hj₀', ↓reduceIte] at h0
      exact hrdiff h0.symm
  · obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
    have hL_eq : bp.left = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun i hi ↦ by
      by_contra hine
      have : 2 ≤ bp.left.card := Finset.one_lt_card.mpr ⟨i, hi, i₀, hi₀, hine⟩
      omega⟩
    have hex_diff : ∃ r₁ r₂ : Fin 4, herzbergerCodeword r₁ i₀ ≠ herzbergerCodeword r₂ i₀ := by
      fin_cases i₀ <;> first | exact ⟨0, 1, by decide⟩ | exact ⟨0, 2, by decide⟩
    obtain ⟨r₁, r₂, hrdiff⟩ := hex_diff
    classical
    let z : Fin 4 → Fin 3 :=
      fun k ↦ if k ∈ bp.left then herzbergerCodeword r₁ k else herzbergerCodeword r₂ k
    have hz : herzbergerTetrad z := by
      rw [hPQ]
      refine ⟨?_, ?_⟩
      · convert hP r₁ using 1; ext i; simp [z, i.2]
      · convert hQ r₂ using 1; ext j
        have hj := Finset.disjoint_right.mp bp.disjoint j.2; simp [z, hj]
    obtain ⟨r₃, hr₃⟩ := hz
    have hR2 : 2 ≤ bp.right.card := by
      have hsum := Finset.card_union_of_disjoint bp.disjoint
      rw [bp.union_eq, Finset.card_univ, Fintype.card_fin, hL_eq, Finset.card_singleton] at hsum
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hR2
    have hj₁' := Finset.disjoint_right.mp bp.disjoint hj₁
    have hj₂' := Finset.disjoint_right.mp bp.disjoint hj₂
    have hr32 : r₃ = r₂ := by
      apply herzbergerCodeword_pair_inj hjne
      · have h1 := congrFun hr₃ j₁; simp only [z, hj₁', ↓reduceIte] at h1; exact h1.symm
      · have h2 := congrFun hr₃ j₂; simp only [z, hj₂', ↓reduceIte] at h2; exact h2.symm
    subst hr32
    have h0 := congrFun hr₃ i₀
    simp only [z, hi₀, ↓reduceIte] at h0
    exact hrdiff h0

/-- **Herzberger's two-triad bottleneck**: `herzbergerTetrad` cannot be represented as a bond of
two triads on `Fin 3` under any permutation of its four places, because the `4` codewords require
`4` distinct mediating values in `Fin 3`. -/
theorem not_two_triad_bond_herzbergerTetrad (σ : Equiv.Perm (Fin 4))
    (S' S'' : Relation (Fin 3) 3) :
    ¬ ∀ x : Fin 4 → Fin 3,
      herzbergerTetrad (x ∘ σ) ↔ ∃ t : Fin 3, S' ![x 0, x 1, t] ∧ S'' ![t, x 2, x 3] := by
  intro hbond
  have hex : ∀ r : Fin 4, ∃ t : Fin 3,
      S' ![(herzbergerCodeword r ∘ σ.symm) 0, (herzbergerCodeword r ∘ σ.symm) 1, t] ∧
      S'' ![t, (herzbergerCodeword r ∘ σ.symm) 2, (herzbergerCodeword r ∘ σ.symm) 3] := by
    intro r
    refine (hbond (herzbergerCodeword r ∘ σ.symm)).mp ⟨r, ?_⟩
    ext i; simp
  choose t ht' ht'' using hex
  obtain ⟨r₁, r₂, hrne, hteq⟩ := Fintype.exists_ne_map_eq_of_card_lt t (by simp)
  let z : Fin 4 → Fin 3 :=
    ![(herzbergerCodeword r₁ ∘ σ.symm) 0, (herzbergerCodeword r₁ ∘ σ.symm) 1,
      (herzbergerCodeword r₂ ∘ σ.symm) 2, (herzbergerCodeword r₂ ∘ σ.symm) 3]
  have hz : herzbergerTetrad (z ∘ σ) := by
    rw [hbond]
    refine ⟨t r₁, ?_, ?_⟩
    · simpa [z] using ht' r₁
    · simpa [z, hteq] using ht'' r₂
  obtain ⟨r₃, hr₃⟩ := hz
  have h0 : z (σ (σ.symm 0)) = herzbergerCodeword r₃ (σ.symm 0) := congrFun hr₃ (σ.symm 0)
  have h1 : z (σ (σ.symm 1)) = herzbergerCodeword r₃ (σ.symm 1) := congrFun hr₃ (σ.symm 1)
  have h2 : z (σ (σ.symm 2)) = herzbergerCodeword r₃ (σ.symm 2) := congrFun hr₃ (σ.symm 2)
  have h3 : z (σ (σ.symm 3)) = herzbergerCodeword r₃ (σ.symm 3) := congrFun hr₃ (σ.symm 3)
  simp only [Equiv.apply_symm_apply, z, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
  have hr31 : r₁ = r₃ :=
    herzbergerCodeword_pair_inj (σ.symm.injective.ne (by decide : (0 : Fin 4) ≠ 1)) h0 h1
  have hr32 : r₂ = r₃ :=
    herzbergerCodeword_pair_inj (σ.symm.injective.ne (by decide : (2 : Fin 4) ≠ 3)) h2 h3
  exact hrne (hr31.trans hr32.symm)

/-- **Four-triad bonding representation of `herzbergerTetrad`**: `herzbergerTetrad` is
representable on `Fin 3` as a bond of four triads `T₁, T₂, T₃, T₄` along four single bonds
`t₁, t₂, t₃, u` (fanning out `x 0` and `x 3` via two teridentities `I_3`). -/
theorem four_triad_bond_herzbergerTetrad :
    ∃ (T₁ T₂ T₃ T₄ : Relation (Fin 3) 3),
      ∀ x : Fin 4 → Fin 3,
        herzbergerTetrad x ↔
          ∃ t₁ t₂ t₃ u : Fin 3,
            T₁ ![x 0, t₁, t₂] ∧ T₂ ![x 1, t₁, t₃] ∧ T₃ ![x 2, t₂, u] ∧ T₄ ![x 3, t₃, u] := by
  let T₂ : Relation (Fin 3) 3 := fun v ↦
    ∃ r : Fin 4,
      v 0 = herzbergerCodeword r 1 ∧ v 1 = herzbergerCodeword r 0 ∧ v 2 = herzbergerCodeword r 3
  let T₃ : Relation (Fin 3) 3 := fun v ↦
    ∃ r : Fin 4,
      v 0 = herzbergerCodeword r 2 ∧ v 1 = herzbergerCodeword r 0 ∧ v 2 = herzbergerCodeword r 3
  refine ⟨pluridentity (Fin 3) 3, T₂, T₃, pluridentity (Fin 3) 3, fun x ↦ ?_⟩
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨herzbergerCodeword r 0, herzbergerCodeword r 0,
      herzbergerCodeword r 3, herzbergerCodeword r 3,
      (pluridentity_three_iff _ _ _).mpr ⟨rfl, rfl⟩,
      ⟨r, rfl, rfl, rfl⟩, ⟨r, rfl, rfl, rfl⟩,
      (pluridentity_three_iff _ _ _).mpr ⟨rfl, rfl⟩⟩
  · rintro ⟨t₁, t₂, t₃, u, hI1, ⟨r₂, hx1, ht1, ht3⟩, ⟨r₃, hx2, ht2, hu⟩, hI4⟩
    rw [pluridentity_three_iff] at hI1 hI4
    rcases hI1 with ⟨rfl, rfl⟩
    rcases hI4 with ⟨rfl, rfl⟩
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at *
    have hr : r₂ = r₃ :=
      herzbergerCodeword_pair_inj (by decide : (0 : Fin 4) ≠ 3)
        (ht1.symm.trans ht2) (ht3.symm.trans hu)
    subst hr
    refine ⟨r₂, funext fun i ↦ ?_⟩
    fin_cases i
    · exact ht1
    · exact hx1
    · exact hx2
    · exact ht3

end Papers.arxiv_2406_14058
