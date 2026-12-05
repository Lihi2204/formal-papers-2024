module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_05859.ModelsQ3
public import Papers.arxiv_2405_05859.Sl2Plus

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Commuting `2 × 2` Matrix Bounds and Direct-Sum Center / `beta` Formulas for `Q3Prod` and `Q4Prod`

Linear-algebraic commuting `2 × 2` matrix bounds and center / maximal abelian ideal dimension
formulas for the direct sums `𝔮₃(λ) ⊕ F^k` (`Q3Prod`) and `𝔮₄(λ, μ) ⊕ F^k` (`Q4Prod`):
- Centralizer characterization for non-scalar `2 × 2` matrices (`N ∈ span {1, M}`), Schur bound
  `finrank ≤ 2` on commutative subspaces of `M₂(F)`, `finrank ≤ 1` on traceless commutative
  subspaces away from characteristic `2`, and `span {1, m}` in characteristic `2` when
  `finrank = 2`.
- Reducible quadratic characteristic polynomial root and eigenvector existence.
- Center and `beta` formulas for `Q3Prod` (`det λ ≠ 0`) and `Q4Prod` (`det λ ≠ 0`, `λ, μ` linearly
  independent).

## Main declarations

- `LieAlgebra.mem_span_one_pair_of_commute`, `LieAlgebra.finrank_le_two_of_commute_matrix_two`,
  `LieAlgebra.finrank_le_one_of_commute_traceless_of_two_ne_zero`,
  `LieAlgebra.eq_span_one_of_commute_traceless_finrank_two`,
  `LieAlgebra.exists_isRoot_charpoly_of_not_irreducible`,
  `LieAlgebra.exists_eigenvector_of_not_irreducible_charpoly`
- `LieAlgebra.Q3Prod.mem_center_iff`, `LieAlgebra.Q3Prod.abelian_lieIdeal_le_center`,
  `LieAlgebra.Q3Prod.finrank_center`, `LieAlgebra.Q3Prod.beta_eq`
- `LieAlgebra.Q4Prod.mem_center_iff`, `LieAlgebra.Q4Prod.abelian_lieIdeal_le_center`,
  `LieAlgebra.Q4Prod.finrank_center`, `LieAlgebra.Q4Prod.beta_eq`

## Source correspondence

- Section 4.2, `2 × 2` commuting endomorphism bounds and product centers in Theorem
  `\label{lPACODIM2b}`: `LieAlgebra.finrank_le_two_of_commute_matrix_two`,
  `LieAlgebra.finrank_le_one_of_commute_traceless_of_two_ne_zero`,
  `LieAlgebra.eq_span_one_of_commute_traceless_finrank_two`, `LieAlgebra.Q3Prod.beta_eq`,
  `LieAlgebra.Q4Prod.beta_eq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace LieAlgebra

section Matrix2x2Commute

variable {F : Type*} [Field F]

/-- A `2 × 2` matrix over a field is non-scalar (`∉ span {1}`) iff some off-diagonal entry is
nonzero or the diagonal entries are unequal. -/
private lemma not_mem_span_one_iff (M : Matrix (Fin 2) (Fin 2) F) :
    M ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ↔
      M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro h; by_contra! hall
    apply h; refine ⟨M 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hall.1, hall.2.1, hall.2.2]
  · rintro h ⟨c, hc⟩
    have h00 : c = M 0 0 := by simpa using congrFun (congrFun hc 0) 0
    have h01 : 0 = M 0 1 := by simpa using congrFun (congrFun hc 0) 1
    have h10 : 0 = M 1 0 := by simpa using congrFun (congrFun hc 1) 0
    have h11 : c = M 1 1 := by simpa using congrFun (congrFun hc 1) 1
    exact h.elim (fun h' ↦ h' h01.symm)
      (·.elim (fun h' ↦ h' h10.symm) (fun h' ↦ h' (h00.symm.trans h11)))

/-- The span of a singleton in a vector space has dimension at most `1`. -/
private lemma finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module F V] (v : V) :
    Module.finrank F (Submodule.span F ({v} : Set V)) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

/-- The span of a pair in a vector space has dimension at most `2`. -/
private lemma finrank_span_pair_le_two {V : Type*} [AddCommGroup V] [Module F V] (u v : V) :
    Module.finrank F (Submodule.span F ({u, v} : Set V)) ≤ 2 := by
  have hle : Submodule.span F ({u, v} : Set V) ≤
      Submodule.span F ({u} : Set V) ⊔ Submodule.span F ({v} : Set V) := by
    rw [← Submodule.span_union, Set.singleton_union]
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F ({u} : Set V))
    (Submodule.span F ({v} : Set V))
  have hu := finrank_span_singleton_le_one (F := F) u
  have hv := finrank_span_singleton_le_one (F := F) v
  omega

/-- Centralizer characterization for a non-scalar `2 × 2` matrix over any field `F`: if
`M ∉ span {1}`, then `M * N = N * M ↔ N ∈ span {1, M}`. -/
theorem mem_span_one_pair_of_commute {M N : Matrix (Fin 2) (Fin 2) F}
    (hM : M ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}) :
    M * N = N * M ↔ N ∈ Submodule.span F ({1, M} : Set (Matrix (Fin 2) (Fin 2) F)) := by
  rw [Submodule.mem_span_pair]
  constructor
  · intro hcomm
    have hc00 := congrFun (congrFun hcomm 0) 0
    have hc01 := congrFun (congrFun hcomm 0) 1
    have hc10 := congrFun (congrFun hcomm 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hc00 hc01 hc10
    rcases (not_mem_span_one_iff M).mp hM with h01 | h10 | hd
    · let b := N 0 1 * (M 0 1)⁻¹; let a := N 0 0 - b * M 0 0
      refine ⟨a, b, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
      · field_simp [h01]
      · field_simp [h01]; linear_combination -hc00
      · field_simp [h01]; linear_combination -hc01
    · let b := N 1 0 * (M 1 0)⁻¹; let a := N 0 0 - b * M 0 0
      refine ⟨a, b, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
      · field_simp [h10]; linear_combination hc00
      · field_simp [h10]
      · field_simp [h10]; linear_combination hc10
    · have hsub : M 0 0 - M 1 1 ≠ 0 := sub_ne_zero.mpr hd
      let b := (N 0 0 - N 1 1) * (M 0 0 - M 1 1)⁻¹; let a := N 0 0 - b * M 0 0
      refine ⟨a, b, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b]
      · field_simp [hsub]; linear_combination -hc01
      · field_simp [hsub]; linear_combination hc10
      · field_simp [hsub]; ring
  · rintro ⟨a, b, rfl⟩
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]

/-- Schur dimension bound for `2 × 2` matrices: any commutative subspace of `M₂(F)` has dimension
at most `2`. -/
theorem finrank_le_two_of_commute_matrix_two (S : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) : Module.finrank F S ≤ 2 := by
  by_cases hsub : S ≤ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)}
  · exact (Submodule.finrank_mono hsub).trans
      ((finrank_span_singleton_le_one (F := F) _).trans (by decide))
  · obtain ⟨M, hMS, hM⟩ : ∃ M ∈ S, M ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} := by
      by_contra! hall; exact hsub hall
    have hle : S ≤ Submodule.span F ({1, M} : Set (Matrix (Fin 2) (Fin 2) F)) := fun N hNS ↦
      (mem_span_one_pair_of_commute hM).mp (hcomm M hMS N hNS)
    exact (Submodule.finrank_mono hle).trans (finrank_span_pair_le_two (F := F) 1 M)

/-- Away from characteristic `2`, any commutative subspace of traceless `2 × 2` matrices (`𝔰𝔩₂(F)`)
has dimension at most `1`. -/
theorem finrank_le_one_of_commute_traceless_of_two_ne_zero (hchar : (2 : F) ≠ 0)
    (S : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (htr : ∀ A ∈ S, Matrix.trace A = 0) : Module.finrank F S ≤ 1 := by
  by_cases hbot : S = ⊥
  · rw [hbot, finrank_bot]; exact Nat.zero_le 1
  · obtain ⟨M, hMS, hM0⟩ : ∃ M ∈ S, M ≠ 0 := by
      by_contra! hall; exact hbot (eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot F).mpr (hall x hx))
    have htr1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) F) = 2 := by simp [Matrix.trace]
    have hM_not_one : M ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} := by
      rw [Submodule.mem_span_singleton]; rintro ⟨c, rfl⟩
      have hc : c * 2 = 0 := by
        have h := htr (c • 1) hMS; rwa [Matrix.trace_smul, smul_eq_mul, htr1] at h
      exact hM0 (by rw [(mul_eq_zero.mp hc).resolve_right hchar, zero_smul])
    have hle : S ≤ Submodule.span F {M} := fun N hNS ↦ by
      rw [Submodule.mem_span_singleton]
      obtain ⟨a, b, hN⟩ := Submodule.mem_span_pair.mp
        ((mem_span_one_pair_of_commute hM_not_one).mp (hcomm M hMS N hNS))
      have ha : a = 0 := by
        have h := htr N hNS
        rw [← hN, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htr1, htr M hMS,
          smul_zero, add_zero, smul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_right hchar
      exact ⟨b, by rw [← hN, ha, zero_smul, zero_add]⟩
    exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one (F := F) M)

/-- If a commutative subspace `S` of traceless `2 × 2` matrices has dimension `2`, then `2 = 0` in
`F` and `S = span {1, m}` for some non-scalar traceless `m ∈ S`. -/
theorem eq_span_one_of_commute_traceless_finrank_two
    (S : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A)
    (htr : ∀ A ∈ S, Matrix.trace A = 0)
    (hdim : Module.finrank F S = 2) :
    (2 : F) = 0 ∧ ∃ m ∈ S, Matrix.trace m = 0 ∧
      m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} ∧
      S = Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) := by
  have hchar : (2 : F) = 0 := by
    by_contra h2
    have hle := finrank_le_one_of_commute_traceless_of_two_ne_zero h2 S hcomm htr
    omega
  have hnot_sub : ¬ S ≤ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} := fun hle ↦ by
    have := (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one (F := F) _)
    omega
  obtain ⟨m, hmS, hm⟩ : ∃ m ∈ S, m ∉ Submodule.span F {(1 : Matrix (Fin 2) (Fin 2) F)} := by
    by_contra! hall; exact hnot_sub hall
  have hle : S ≤ Submodule.span F ({1, m} : Set (Matrix (Fin 2) (Fin 2) F)) := fun N hNS ↦
    (mem_span_one_pair_of_commute hm).mp (hcomm m hmS N hNS)
  have hspan_le := finrank_span_pair_le_two (F := F) (1 : Matrix (Fin 2) (Fin 2) F) m
  exact ⟨hchar, m, hmS, htr m hmS, hm, Submodule.eq_of_le_of_finrank_le hle (by omega)⟩

/-- If the characteristic polynomial of a `2 × 2` matrix over `F` is not irreducible, then it has a
root in `F`. -/
theorem exists_isRoot_charpoly_of_not_irreducible (M : Matrix (Fin 2) (Fin 2) F)
    (hred : ¬ Irreducible M.charpoly) : ∃ r : F, M.charpoly.IsRoot r := by
  by_contra! hno
  apply hred
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ hno
  have hdeg : M.charpoly.natDegree = 2 := by simp
  simp [hdeg]

/-- If the characteristic polynomial of a `2 × 2` matrix `M` over `F` is not irreducible, then `M`
admits a nonzero eigenvector in `Fin 2 → F`. -/
theorem exists_eigenvector_of_not_irreducible_charpoly (M : Matrix (Fin 2) (Fin 2) F)
    (hred : ¬ Irreducible M.charpoly) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ ∃ r : F, M.mulVec v = r • v := by
  obtain ⟨r, hr⟩ := exists_isRoot_charpoly_of_not_irreducible M hred
  have hdet : Matrix.det (M - r • 1) = 0 := by
    rw [Matrix.charpoly_fin_two] at hr
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.det_fin_two] at hr
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one, mul_zero, sub_zero]
    linear_combination hr
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdet
  refine ⟨v, hv_ne, r, sub_eq_zero.mp ?_⟩
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec] using hv0

end Matrix2x2Commute

namespace Q3Prod

section Field

variable {F : Type*} [Field F] {lam : Matrix (Fin 2) (Fin 2) F}

/-- In `Q3Prod F lam k` with `trace lam = 0` and `det lam ≠ 0`, the center consists precisely of
`{0} × AbelianLie F k`. -/
theorem mem_center_iff (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0) {k : ℕ}
    {p : Q3Prod F lam k} :
    let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
    p ∈ _root_.LieAlgebra.center F (Q3Prod F lam k) ↔ p.1 = 0 := by
  let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
  have _ := Q3Lie.isSimple_of_det_ne_zero htr hdet
  exact mem_center_prod_abelianLie_iff
    ((_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (Q3Lie F lam)).mp inferInstance)

/-- In `Q3Prod F lam k` with `trace lam = 0` and `det lam ≠ 0`, every abelian Lie ideal is contained
in the center. -/
theorem abelian_lieIdeal_le_center (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0)
    {k : ℕ} (I : let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr;
      LieIdeal F (Q3Prod F lam k))
    (hAb : let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr;
      _root_.IsLieAbelian I) :
    let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
    I ≤ _root_.LieAlgebra.center F (Q3Prod F lam k) := by
  let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
  have _ := Q3Lie.isSimple_of_det_ne_zero htr hdet
  exact abelian_lieIdeal_prod_le_center
    ((_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (Q3Lie F lam)).mp inferInstance)
    I hAb

/-- The center of `Q3Prod F lam k` (`trace lam = 0`, `det lam ≠ 0`) has dimension `k`. -/
@[simp]
theorem finrank_center (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0) (k : ℕ) :
    let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
    Module.finrank F (_root_.LieAlgebra.center F (Q3Prod F lam k)) = k := by
  let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
  have _ := Q3Lie.isSimple_of_det_ne_zero htr hdet
  exact finrank_center_prod_abelianLie
    ((_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (Q3Lie F lam)).mp inferInstance) k

/-- The maximal dimension of an abelian Lie ideal of `Q3Prod F lam k` (`trace lam = 0`,
`det lam ≠ 0`) is `k`. -/
@[simp]
theorem beta_eq (htr : Matrix.trace lam = 0) (hdet : Matrix.det lam ≠ 0) (k : ℕ) :
    let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
    beta F (Q3Prod F lam k) = k := by
  let _ := Q3Lie.instLieRing htr; let _ := Q3Lie.instLieAlgebra htr
  have _ := Q3Lie.isSimple_of_det_ne_zero htr hdet
  exact beta_prod_abelianLie
    ((_root_.LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals F (Q3Lie F lam)).mp inferInstance) k

end Field

end Q3Prod

namespace Q4Prod

section Field

variable {F : Type*} [Field F] {lam mu : Matrix (Fin 2) (Fin 2) F}

/-- Over any field `F`, if `trace lam = trace mu = 0`, `lam * mu = mu * lam`, `det lam ≠ 0`, and
`lam, mu` are linearly independent, then `Q4Lie F lam mu` has no nonzero abelian Lie ideals. -/
theorem no_nonzero_abelian_ideal_Q4Lie (htr₁ : Matrix.trace lam = 0)
    (htr₂ : Matrix.trace mu = 0) (hcomm : lam * mu = mu * lam) (hdet : Matrix.det lam ≠ 0)
    (hlin : LinearIndependent F ![lam, mu]) :
    let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    ∀ J : LieIdeal F (Q4Lie F lam mu), _root_.IsLieAbelian J → J = ⊥ := by
  let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
  change ∀ J : LieIdeal F (Q4Lie F lam mu), _root_.IsLieAbelian J → J = ⊥
  intro J hAb
  have hxy_zero : ∀ z ∈ J, z.toQ4.coords 2 = 0 ∧ z.toQ4.coords 3 = 0 := fun z hz ↦ by
    let c₂ := z.toQ4.coords 2; let c₃ := z.toQ4.coords 3
    by_contra! h23
    have hc23 : c₂ ≠ 0 ∨ c₃ ≠ 0 := by
      by_cases h2 : c₂ = 0; · exact Or.inr (h23 h2)
      · exact Or.inl h2
    let w := ⁅Q4Lie.h F lam mu, z⁆; have hwJ : w ∈ J := J.lie_mem hz
    let p := lam 0 0 * c₂ + lam 1 0 * c₃; let q := lam 0 1 * c₂ + lam 1 1 * c₃
    have hw_eq : w = p • Q4Lie.x F lam mu + q • Q4Lie.y F lam mu := by
      dsimp only [w, p, q]; ext i; fin_cases i <;> simp [c₂, c₃]
    have hpq_ne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! hpq
      have hd0 : Matrix.det lam * c₂ = 0 := by
        rw [Matrix.det_fin_two]; linear_combination lam 1 1 * hpq.1 - lam 1 0 * hpq.2
      have hd1 : Matrix.det lam * c₃ = 0 := by
        rw [Matrix.det_fin_two]; linear_combination -lam 0 1 * hpq.1 + lam 0 0 * hpq.2
      exact hc23.elim (fun h ↦ h ((mul_eq_zero.mp hd0).resolve_left hdet))
        (fun h ↦ h ((mul_eq_zero.mp hd1).resolve_left hdet))
    have hxh : q • Q4Lie.h F lam mu ∈ J := by
      have hm : ⁅Q4Lie.x F lam mu, w⁆ ∈ J := J.lie_mem hwJ
      rwa [show ⁅Q4Lie.x F lam mu, w⁆ = q • Q4Lie.h F lam mu by
        rw [hw_eq]; simp [lie_add, lie_smul]] at hm
    have hyh : (-p) • Q4Lie.h F lam mu ∈ J := by
      have hm : ⁅Q4Lie.y F lam mu, w⁆ ∈ J := J.lie_mem hwJ
      rwa [show ⁅Q4Lie.y F lam mu, w⁆ = (-p) • Q4Lie.h F lam mu by
        rw [hw_eq]; simp [lie_add, lie_smul]] at hm
    have hhJ : Q4Lie.h F lam mu ∈ J := hpq_ne.elim
      (fun hp ↦ by
        have hm := J.smul_mem (-p)⁻¹ hyh; rwa [inv_smul_smul₀ (neg_ne_zero.mpr hp)] at hm)
      (fun hq ↦ by have hm := J.smul_mem q⁻¹ hxh; rwa [inv_smul_smul₀ hq] at hm)
    let u₁ := ⁅Q4Lie.h F lam mu, Q4Lie.x F lam mu⁆
    let u₂ := ⁅Q4Lie.h F lam mu, Q4Lie.y F lam mu⁆
    have hu₁J : u₁ ∈ J := by
      have hm : ⁅Q4Lie.x F lam mu, Q4Lie.h F lam mu⁆ ∈ J := J.lie_mem hhJ
      rw [← lie_skew] at hm; exact neg_neg u₁ ▸ J.neg_mem hm
    have hu₂J : u₂ ∈ J := by
      have hm : ⁅Q4Lie.y F lam mu, Q4Lie.h F lam mu⁆ ∈ J := J.lie_mem hhJ
      rw [← lie_skew] at hm; exact neg_neg u₂ ▸ J.neg_mem hm
    have hbr : ⁅u₁, u₂⁆ = 0 := by
      simpa using congrArg Subtype.val (hAb.trivial ⟨u₁, hu₁J⟩ ⟨u₂, hu₂J⟩)
    have h0 := congrArg (fun v : Q4Lie F lam mu ↦ v.toQ4.coords 0) hbr
    dsimp only [u₁, u₂] at h0; rw [Q4Lie.lie_h_x, Q4Lie.lie_h_y] at h0
    simp only [Q4Lie.bracket_toQ4, Q4Lie.add_toQ4, Q4Lie.smul_toQ4, Q4Lie.zero_toQ4,
      Q4.zero_coords, Pi.zero_apply, Q4Bracket_coords, Q4.bracketCoords_zero, Q4.add_coords,
      Q4.smul_coords, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Q4Lie.x_toQ4, Q4Lie.y_toQ4,
      Q4.x_coords_2, Q4.x_coords_3, Q4.y_coords_2, Q4.y_coords_3] at h0
    have hdet0 : Matrix.det lam = 0 := by rw [Matrix.det_fin_two]; linear_combination h0
    exact hdet hdet0
  rw [eq_bot_iff]; intro z hz; rw [LieSubmodule.mem_bot]
  obtain ⟨hc2, hc3⟩ := hxy_zero z hz
  have hxJ : ⁅Q4Lie.x F lam mu, z⁆ ∈ J := J.lie_mem hz
  have hyJ : ⁅Q4Lie.y F lam mu, z⁆ ∈ J := J.lie_mem hz
  obtain ⟨hx2, hx3⟩ := hxy_zero _ hxJ
  obtain ⟨hy2, hy3⟩ := hxy_zero _ hyJ
  simp only [Q4Lie.bracket_toQ4, Q4Bracket_coords, Q4.bracketCoords_two, Q4.bracketCoords_three,
    Q4Lie.x_toQ4, Q4Lie.y_toQ4, Q4.x_coords_0, Q4.x_coords_1, Q4.x_coords_2, Q4.x_coords_3,
    Q4.y_coords_0, Q4.y_coords_1, Q4.y_coords_2, Q4.y_coords_3, hc2, hc3] at hx2 hx3 hy2 hy3
  have hcomb : z.toQ4.coords 0 • lam + z.toQ4.coords 1 • mu = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
    · linear_combination -hx2
    · linear_combination -hx3
    · linear_combination -hy2
    · linear_combination -hy3
  have h01 := (Fintype.linearIndependent_iff.mp hlin) ![z.toQ4.coords 0, z.toQ4.coords 1]
    (by simpa [Fin.sum_univ_two] using hcomb)
  ext i; fin_cases i
  · exact h01 0
  · exact h01 1
  · exact hc2
  · exact hc3

/-- In `Q4Prod F lam mu k` (`tr λ = tr μ = 0`, `λμ = μλ`, `det λ ≠ 0`, `λ, μ` linearly independent),
the center consists precisely of `{0} × AbelianLie F k`. -/
theorem mem_center_iff (htr₁ : Matrix.trace lam = 0) (htr₂ : Matrix.trace mu = 0)
    (hcomm : lam * mu = mu * lam) (hdet : Matrix.det lam ≠ 0)
    (hlin : LinearIndependent F ![lam, mu]) {k : ℕ} {p : Q4Prod F lam mu k} :
    let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    p ∈ _root_.LieAlgebra.center F (Q4Prod F lam mu k) ↔ p.1 = 0 := by
  let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
  exact mem_center_prod_abelianLie_iff (no_nonzero_abelian_ideal_Q4Lie htr₁ htr₂ hcomm hdet hlin)

/-- In `Q4Prod F lam mu k` (`tr λ = tr μ = 0`, `λμ = μλ`, `det λ ≠ 0`, `λ, μ` linearly independent),
every abelian Lie ideal is contained in the center. -/
theorem abelian_lieIdeal_le_center (htr₁ : Matrix.trace lam = 0) (htr₂ : Matrix.trace mu = 0)
    (hcomm : lam * mu = mu * lam) (hdet : Matrix.det lam ≠ 0)
    (hlin : LinearIndependent F ![lam, mu]) {k : ℕ}
    (I : let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm;
      LieIdeal F (Q4Prod F lam mu k))
    (hAb : let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm
      let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
      _root_.IsLieAbelian I) :
    let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    I ≤ _root_.LieAlgebra.center F (Q4Prod F lam mu k) := by
  let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
  exact abelian_lieIdeal_prod_le_center
    (no_nonzero_abelian_ideal_Q4Lie htr₁ htr₂ hcomm hdet hlin) I hAb

/-- The center of `Q4Prod F lam mu k` (`tr λ = tr μ = 0`, `λμ = μλ`, `det λ ≠ 0`, `λ, μ` linearly
independent) has dimension `k`. -/
@[simp]
theorem finrank_center (htr₁ : Matrix.trace lam = 0) (htr₂ : Matrix.trace mu = 0)
    (hcomm : lam * mu = mu * lam) (hdet : Matrix.det lam ≠ 0)
    (hlin : LinearIndependent F ![lam, mu]) (k : ℕ) :
    let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    Module.finrank F (_root_.LieAlgebra.center F (Q4Prod F lam mu k)) = k := by
  let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
  exact finrank_center_prod_abelianLie (no_nonzero_abelian_ideal_Q4Lie htr₁ htr₂ hcomm hdet hlin) k

/-- The maximal dimension of an abelian Lie ideal of `Q4Prod F lam mu k` (`tr λ = tr μ = 0`,
`λμ = μλ`, `det λ ≠ 0`, `λ, μ` linearly independent) is `k`. -/
@[simp]
theorem beta_eq (htr₁ : Matrix.trace lam = 0) (htr₂ : Matrix.trace mu = 0)
    (hcomm : lam * mu = mu * lam) (hdet : Matrix.det lam ≠ 0)
    (hlin : LinearIndependent F ![lam, mu]) (k : ℕ) :
    let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
    beta F (Q4Prod F lam mu k) = k := by
  let _ := Q4Lie.instLieRing htr₁ htr₂ hcomm; let _ := Q4Lie.instLieAlgebra htr₁ htr₂ hcomm
  exact beta_prod_abelianLie (no_nonzero_abelian_ideal_Q4Lie htr₁ htr₂ hcomm hdet hlin) k

end Field

end Q4Prod

end LieAlgebra

end Papers.arxiv_2405_05859
