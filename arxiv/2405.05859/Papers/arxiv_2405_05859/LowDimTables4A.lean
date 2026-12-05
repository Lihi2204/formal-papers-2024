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

public import Papers.arxiv_2405_05859.LowDimTables

/-!
# Four-Dimensional Nilpotent Complex Poisson Algebras (First Half of Table 2)

Complete computations of all six maximal abelian dimension invariants `alpha`, `beta`, `alphaA`,
`betaA`, `alphaL`, and `betaL` for the first seven non-trivial 4-dimensional nilpotent complex
Poisson algebras `P407`, `P408`, `P409`, `P410` (for every parameter `p : ℂ`), `P412`, `P414`, and
`P415`, together with the strict invariant separation `alphaA < alphaL` and `betaA < betaL` for the
nilpotent algebra `P412`.

## Main declarations

- `PoissonAlgebra.P407` ($\mathcal{P}_{4,7}$): `(2, 2, 3, 3, 3, 3)` via `P407.invariants`
- `PoissonAlgebra.P408` ($\mathcal{P}_{4,8}$): `(2, 2, 3, 3, 3, 3)` via `P408.invariants`
- `PoissonAlgebra.P409` ($\mathcal{P}_{4,9}$): `(3, 3, 3, 3, 3, 3)` via `P409.invariants`
- `PoissonAlgebra.P410` ($\mathcal{P}_{4,10}^p$, all `p : ℂ`): `(2, 2, 2, 2, 3, 3)` via
  `P410.invariants`
- `PoissonAlgebra.P412` ($\mathcal{P}_{4,12}$): `(2, 2, 2, 2, 3, 3)` via `P412.invariants` and
  `P412.alphaA_lt_alphaL_and_betaA_lt_betaL`
- `PoissonAlgebra.P414` ($\mathcal{P}_{4,14}$): `(3, 3, 3, 3, 3, 3)` via `P414.invariants`
- `PoissonAlgebra.P415` ($\mathcal{P}_{4,15}$): `(2, 2, 3, 3, 3, 3)` via `P415.invariants`

## Source correspondence

- Table `\label{tab2}` (4-dimensional nilpotent complex Poisson algebras, entries
  $\mathcal{P}_{4,7}$–$\mathcal{P}_{4,10}^p$, $\mathcal{P}_{4,12}$, $\mathcal{P}_{4,14}$,
  $\mathcal{P}_{4,15}$): `P407.invariants`, `P408.invariants`, `P409.invariants`,
  `P410.invariants`, `P412.invariants`, `P414.invariants`, `P415.invariants`.
- Section 4 remark on $\mathcal{P}_{4,12}$: `P412.alphaA_lt_alphaL_and_betaA_lt_betaL`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

section Shared4DHelpers

private lemma isPoissonBracket_of_spanE4
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    {b : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    (hb_self : ∀ x : Fin 4 → ℂ, b x x = 0)
    (hb3 : ∀ x y : Fin 4 → ℂ, ∀ i : Fin 4, i ≠ 3 → b x y i = 0)
    (hkill : ∀ u v : Fin 4 → ℂ, (∀ i : Fin 4, i ≠ 3 → u i = 0) →
      b u v = 0 ∧ b v u = 0 ∧ m u v = 0)
    (hbm : ∀ x y z : Fin 4 → ℂ, b (m x y) z = 0) :
    IsPoissonBracket (CommAssocSpace.liftBil (hcomm := hcomm) (hassoc := hassoc) b) := by
  refine CommAssocSpace.isPoissonBracket_liftBil hb_self (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · rw [(hkill (b y z) x (hb3 y z)).2.1, (hkill (b z x) y (hb3 z x)).2.1,
      (hkill (b x y) z (hb3 x y)).2.1, add_zero, add_zero]
  · rw [hbm x y z, (hkill (b x z) y (hb3 x z)).2.2, hcomm x (b y z),
      (hkill (b y z) x (hb3 y z)).2.2, add_zero]

private lemma isIdeal_ker_coord_of
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    {B : CommAssocSpace m hcomm hassoc →ₗ[ℂ] CommAssocSpace m hcomm hassoc →ₗ[ℂ]
      CommAssocSpace m hcomm hassoc}
    (hPB : IsPoissonBracket B) (k : Fin 4)
    (hm : ∀ x y : CommAssocSpace m hcomm hassoc, (x * y).val k = 0)
    (hb : ∀ x y : CommAssocSpace m hcomm hassoc, (B x y).val k = 0) :
    IsIdeal B (LinearMap.ker (CommAssocSpace.coord k)) := by
  rw [isIdeal_iff_of_isPoissonBracket hPB]
  intro x _ y; exact ⟨hm x y, hb x y⟩

private lemma isIdeal_ker_coord_pair_of
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    {B : CommAssocSpace m hcomm hassoc →ₗ[ℂ] CommAssocSpace m hcomm hassoc →ₗ[ℂ]
      CommAssocSpace m hcomm hassoc}
    (hPB : IsPoissonBracket B) (i j : Fin 4)
    (hm : ∀ x y : CommAssocSpace m hcomm hassoc, (x * y).val i = 0 ∧ (x * y).val j = 0)
    (hb : ∀ x y : CommAssocSpace m hcomm hassoc, (B x y).val i = 0 ∧ (B x y).val j = 0) :
    IsIdeal B (LinearMap.ker (LinearMap.prod
      (CommAssocSpace.coord i) (CommAssocSpace.coord j))) := by
  rw [isIdeal_iff_of_isPoissonBracket hPB]
  intro x _ y
  exact ⟨(mem_ker_prod_iff _ _ _).mpr (hm x y), (mem_ker_prod_iff _ _ _).mpr (hb x y)⟩

private lemma isLieIdeal_ker_coord_of
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    {B : CommAssocSpace m hcomm hassoc →ₗ[ℂ] CommAssocSpace m hcomm hassoc →ₗ[ℂ]
      CommAssocSpace m hcomm hassoc}
    (hPB : IsPoissonBracket B) (k : Fin 4)
    (hb : ∀ x y : CommAssocSpace m hcomm hassoc, (B x y).val k = 0) :
    IsLieIdeal B (LinearMap.ker (CommAssocSpace.coord k)) := by
  rw [isLieIdeal_iff_of_isPoissonBracket hPB]
  intro x _ y; exact hb x y

private lemma invariants_222233 {P : Type*} [NonUnitalCommRing P] [Module ℂ P]
    [IsScalarTower ℂ P P] [FiniteDimensional ℂ P] {B : P →ₗ[ℂ] P →ₗ[ℂ] P}
    (hdim : Module.finrank ℂ P = 4) {x₂ y₂ : P} (hbr : B x₂ y₂ ≠ 0)
    {I : Submodule ℂ P} (hI : IsIdeal B I) (hAb : IsAbelian B I) (hIdim : Module.finrank ℂ I = 2)
    (haA_ub : alphaA ℂ P ≤ 2)
    {IL : Submodule ℂ P} (hIL : IsLieIdeal B IL) (hILAb : IsLieAbelian B IL)
    (hILdim : Module.finrank ℂ IL = 3) :
    alpha ℂ B = 2 ∧ beta ℂ B = 2 ∧ alphaA ℂ P = 2 ∧ betaA ℂ P = 2 ∧
      alphaL ℂ B = 3 ∧ betaL ℂ B = 3 := by
  have hb : 2 ≤ beta ℂ B := hIdim ▸ finrank_le_beta ℂ hI hAb
  have hbL : 3 ≤ betaL ℂ B := hILdim ▸ finrank_le_betaL ℂ hIL hILAb
  have haL : alphaL ℂ B ≤ 3 := by
    have h := alphaL_le_pred_of_bracket_ne_zero (F := ℂ) hbr; omega
  have h1 := beta_le_alpha ℂ B
  have h2 := alpha_le_alphaA ℂ B
  have h3 := beta_le_betaA ℂ B
  have h4 := betaA_le_alphaA ℂ (P := P)
  have h5 := betaL_le_alphaL ℂ B
  omega

private lemma sq_add_sq_zero_dichotomy
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm3 : ∀ x y : Fin 4 → ℂ, m x y 3 = x 0 * y 0 + x 1 * y 1)
    {A : Submodule ℂ (CommAssocSpace m hcomm hassoc)} (hAAb : IsAssocAbelian A) :
    (∀ x ∈ A, x.val 0 = Complex.I * x.val 1) ∨
      (∀ x ∈ A, x.val 0 = -Complex.I * x.val 1) := by
  have heach : ∀ x ∈ A, x.val 0 = Complex.I * x.val 1 ∨ x.val 0 = -Complex.I * x.val 1 := by
    intro x hx
    have hx3 := congrArg (fun v : CommAssocSpace m hcomm hassoc ↦ v.val 3) (hAAb x hx x hx)
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, hm3, Pi.zero_apply] at hx3
    have hfac : (x.val 0 - Complex.I * x.val 1) * (x.val 0 + Complex.I * x.val 1) = 0 := by
      calc (x.val 0 - Complex.I * x.val 1) * (x.val 0 + Complex.I * x.val 1)
          = x.val 0 * x.val 0 - (Complex.I * Complex.I) * (x.val 1 * x.val 1) := by ring
        _ = x.val 0 * x.val 0 + x.val 1 * x.val 1 := by rw [Complex.I_mul_I]; ring
        _ = 0 := hx3
    rcases mul_eq_zero.mp hfac with h | h
    · left; exact sub_eq_zero.mp h
    · right; calc x.val 0 = -(Complex.I * x.val 1) := eq_neg_of_add_eq_zero_left h
        _ = -Complex.I * x.val 1 := by ring
  by_contra hmix
  rw [not_or] at hmix
  rcases not_forall.mp hmix.1 with ⟨u, huA⟩
  rcases not_forall.mp hmix.2 with ⟨v, hvA⟩
  rw [Classical.not_imp] at huA hvA
  have hu : u.val 0 = -Complex.I * u.val 1 := (heach u huA.1).resolve_left huA.2
  have hv : v.val 0 = Complex.I * v.val 1 := (heach v hvA.1).resolve_right hvA.2
  have hu1 : u.val 1 ≠ 0 := fun h ↦ huA.2 (by simp [hu, h])
  have hv1 : v.val 1 ≠ 0 := fun h ↦ hvA.2 (by simp [hv, h])
  have huv3 := congrArg (fun w : CommAssocSpace m hcomm hassoc ↦ w.val 3)
    (hAAb u huA.1 v hvA.1)
  rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, hm3, Pi.zero_apply, hu, hv] at huv3
  have hprod : 2 * u.val 1 * v.val 1 = 0 := by
    calc 2 * u.val 1 * v.val 1
        = -(Complex.I * Complex.I) * u.val 1 * v.val 1 + u.val 1 * v.val 1 := by
          rw [Complex.I_mul_I]; ring
      _ = -Complex.I * u.val 1 * (Complex.I * v.val 1) + u.val 1 * v.val 1 := by ring
      _ = 0 := huv3
  rcases mul_eq_zero.mp hprod with h2u | hv0
  · rcases mul_eq_zero.mp h2u with h2 | hu0
    · norm_num at h2
    · exact hu1 hu0
  · exact hv1 hv0

private lemma invariants_sq_add_sq_common
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm3 : ∀ x y : Fin 4 → ℂ, m x y 3 = x 0 * y 0 + x 1 * y 1)
    (hm_other : ∀ x y : Fin 4 → ℂ, ∀ i : Fin 4, i ≠ 3 → m x y i = 0)
    {B : CommAssocSpace m hcomm hassoc →ₗ[ℂ] CommAssocSpace m hcomm hassoc →ₗ[ℂ]
      CommAssocSpace m hcomm hassoc}
    (hPB : IsPoissonBracket B)
    (hb0 : ∀ x y : CommAssocSpace m hcomm hassoc, (B x y).val 0 = 0)
    (hb1 : ∀ x y : CommAssocSpace m hcomm hassoc, (B x y).val 1 = 0)
    (hbr_sub : B (CommAssocSpace.basis 0 - Complex.I • CommAssocSpace.basis 1)
      (CommAssocSpace.basis 2) ≠ 0)
    (hbr_add : B (CommAssocSpace.basis 0 + Complex.I • CommAssocSpace.basis 1)
      (CommAssocSpace.basis 2) ≠ 0)
    (hIab : IsAbelian B (LinearMap.ker (LinearMap.prod
      (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))))
    (hILab : IsLieAbelian B (LinearMap.ker (CommAssocSpace.coord 0))) :
    alpha ℂ B = 2 ∧ beta ℂ B = 2 ∧ alphaA ℂ (CommAssocSpace m hcomm hassoc) = 3 ∧
      betaA ℂ (CommAssocSpace m hcomm hassoc) = 3 ∧ alphaL ℂ B = 3 ∧ betaL ℂ B = 3 := by
  let P := CommAssocSpace m hcomm hassoc
  have hdim : Module.finrank ℂ P = 3 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, hm3,
      CommAssocSpace.basis_val_eq] at h3
    simp at h3
  let I : Submodule ℂ P :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))
  have hI : IsIdeal B I := isIdeal_ker_coord_pair_of hPB 0 1
    (fun x y ↦ ⟨hm_other x.val y.val 0 (by decide), hm_other x.val y.val 1 (by decide)⟩)
    (fun x y ↦ ⟨hb0 x y, hb1 x y⟩)
  let IA : Submodule ℂ P :=
    LinearMap.ker (CommAssocSpace.coord 0 - Complex.I • CommAssocSpace.coord 1)
  have hIA : IsAssocIdeal IA := fun x _ y ↦ by
    change (x * y).val 0 - Complex.I * (x * y).val 1 = 0
    rw [CommAssocSpace.mul_val, hm_other _ _ 0 (by decide), hm_other _ _ 1 (by decide)]
    ring
  have hIAAb : IsAssocAbelian IA := fun x hx y hy ↦ by
    have hx' : x.val 0 = Complex.I * x.val 1 := sub_eq_zero.mp hx
    have hy' : y.val 0 = Complex.I * y.val 1 := sub_eq_zero.mp hy
    apply ext_val4
    · exact hm_other _ _ 0 (by decide)
    · exact hm_other _ _ 1 (by decide)
    · exact hm_other _ _ 2 (by decide)
    · change m x.val y.val 3 = 0
      rw [hm3, hx', hy']
      calc (Complex.I * x.val 1) * (Complex.I * y.val 1) + x.val 1 * y.val 1
          = (Complex.I * Complex.I + 1) * (x.val 1 * y.val 1) := by ring
        _ = 0 := by rw [Complex.I_mul_I]; ring
  have hIAdim : Module.finrank ℂ IA = 3 := by
    rw [finrank_ker_func (v := CommAssocSpace.basis 0) (by simp), finrank_commAssoc_fin]
  let IA2 : Submodule ℂ P :=
    LinearMap.ker (CommAssocSpace.coord 0 + Complex.I • CommAssocSpace.coord 1)
  have hIA2dim : Module.finrank ℂ IA2 = 3 := by
    rw [finrank_ker_func (v := CommAssocSpace.basis 0) (by simp), finrank_commAssoc_fin]
  have ha_ub : ∀ A : Submodule ℂ P, IsAbelian B A → Module.finrank ℂ A ≤ 2 := by
    intro A hAAb
    have hAAss : IsAssocAbelian A := hAAb.isAssocAbelian
    rw [isAbelian_iff] at hAAb
    rcases sq_add_sq_zero_dichotomy hm3 hAAss with hsub | hadd
    · have hle : A ≤ IA := fun x hx ↦ show x.val 0 - Complex.I * x.val 1 = 0 from
        sub_eq_zero.mpr (hsub x hx)
      have hu : (CommAssocSpace.basis 0 - Complex.I • CommAssocSpace.basis 1 : P) ∈ IA := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          CommAssocSpace.coord_apply, CommAssocSpace.coord_apply, CommAssocSpace.sub_val,
          CommAssocSpace.smul_val]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, CommAssocSpace.basis_val,
          Fin.isValue, ↓reduceIte, Fin.reduceEq]
        calc (1 : ℂ) - Complex.I * 0 - Complex.I * (0 - Complex.I * 1)
            = 1 + Complex.I * Complex.I := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      have hv : (CommAssocSpace.basis 2 : P) ∈ IA := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          CommAssocSpace.coord_apply, CommAssocSpace.coord_apply]
        simp [CommAssocSpace.basis_val]
      have hnot : ¬ ((CommAssocSpace.basis 0 - Complex.I • CommAssocSpace.basis 1 : P) ∈ A ∧
          (CommAssocSpace.basis 2 : P) ∈ A) := fun ⟨h1, h2⟩ ↦ hbr_sub (hAAb _ h1 _ h2).2
      have hbound := finrank_le_pred_of_le_proper hle hu hv hnot
      omega
    · have hle : A ≤ IA2 := fun x hx ↦ show x.val 0 + Complex.I * x.val 1 = 0 by
        rw [hadd x hx]; ring
      have hu : (CommAssocSpace.basis 0 + Complex.I • CommAssocSpace.basis 1 : P) ∈ IA2 := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          CommAssocSpace.coord_apply, CommAssocSpace.coord_apply, CommAssocSpace.add_val,
          CommAssocSpace.smul_val]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, CommAssocSpace.basis_val,
          Fin.isValue, ↓reduceIte, Fin.reduceEq]
        calc (1 : ℂ) + Complex.I * 0 + Complex.I * (0 + Complex.I * 1)
            = 1 + Complex.I * Complex.I := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      have hv : (CommAssocSpace.basis 2 : P) ∈ IA2 := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          CommAssocSpace.coord_apply, CommAssocSpace.coord_apply]
        simp [CommAssocSpace.basis_val]
      have hnot : ¬ ((CommAssocSpace.basis 0 + Complex.I • CommAssocSpace.basis 1 : P) ∈ A ∧
          (CommAssocSpace.basis 2 : P) ∈ A) := fun ⟨h1, h2⟩ ↦ hbr_add (hAAb _ h1 _ h2).2
      have hbound := finrank_le_pred_of_le_proper hle hu hv hnot
      omega
  exact invariants_of_poisson_bound hdim hmul hbr_sub hI hIab (finrank_ker_coord_pair (by decide))
    ha_ub hIA hIAAb hIAdim (isLieIdeal_ker_coord_of hPB 0 hb0) hILab (finrank_ker_coord 0)

end Shared4DHelpers

/-! ### Table 2: 4-dimensional nilpotent complex Poisson algebras -/

namespace P407

/-- Associative multiplication `e₁ · e₁ = e₄` of `P407`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := diagDyad 0 3

/-- Commutativity of `P407.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  apply ext_fin4 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

/-- Associativity of `P407.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin4 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring

end P407

/-- The 4-dimensional nilpotent complex Poisson algebra `P407`
(`e₁ · e₁ = e₄`, `[e₂, e₃] = e₄`). -/
abbrev P407 : Type := CommAssocSpace P407.mul P407.mul_comm P407.mul_assoc

namespace P407

/-- Poisson bracket `[e₂, e₃] = e₄` on `P407`. -/
def bracket : P407 →ₗ[ℂ] P407 →ₗ[ℂ] P407 :=
  CommAssocSpace.liftBil (skewDyad 1 2 3)

/-- `P407.bracket` is a valid Poisson bracket on `P407`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine isPoissonBracket_of_spanE4 (fun x ↦ ?_) (fun x y i hi ↦ ?_) (fun u v hu ↦ ?_)
    (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · fin_cases i
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · exact absurd rfl hi
  · refine ⟨by apply ext_fin4 <;> simp [skewDyad_apply, hu 1 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [skewDyad_apply, hu 1 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [mul, diagDyad_apply, hu 0 (by decide)]⟩
  · apply ext_fin4 <;> simp [mul, skewDyad_apply]

/-- The maximal abelian dimension invariants of `P407` are `(2, 2, 3, 3, 3, 3)`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P407 = 3 ∧ betaA ℂ P407 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hdim : Module.finrank ℂ P407 = 3 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P407) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P407 ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  have hbr : bracket (CommAssocSpace.basis 1) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P407 ↦ v.val 3) h; simp [bracket] at h3
  let I : Submodule ℂ P407 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))
  have hI : IsIdeal bracket I := isIdeal_ker_coord_pair_of isPoissonBracket 0 1
    (fun x y ↦ ⟨by rw [CommAssocSpace.mul_val]; simp [mul],
      by rw [CommAssocSpace.mul_val]; simp [mul]⟩)
    (fun x y ↦ ⟨by simp [bracket], by simp [bracket]⟩)
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, hy1⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy0 hy1
    refine ⟨?_, ?_⟩
    · apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx0, hy0])
    · apply ext_val4 <;> simp [bracket, hx1, hy1]
  let IA : Submodule ℂ P407 := LinearMap.ker (CommAssocSpace.coord 0)
  have hIA : IsAssocIdeal IA := fun x _ y ↦ by
    change (x * y).val 0 = 0; rw [CommAssocSpace.mul_val]; simp [mul]
  have hIAAb : IsAssocAbelian IA := fun x hx y hy ↦ by
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val4 <;> (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx0, hy0])
  have ha_ub : ∀ A : Submodule ℂ P407, IsAbelian bracket A → Module.finrank ℂ A ≤ 2 := by
    intro A hAAb
    rw [isAbelian_iff] at hAAb
    have hle : A ≤ IA := fun x hx ↦ by
      change x.val 0 = 0
      simpa [mul] using congrArg (fun v : P407 ↦ v.val 3) ((hAAb x hx x hx).1)
    have hnot : ¬ ((CommAssocSpace.basis 1 : P407) ∈ A ∧
        (CommAssocSpace.basis 2 : P407) ∈ A) := fun ⟨h1, h2⟩ ↦ hbr (hAAb _ h1 _ h2).2
    have hbound := finrank_le_pred_of_le_proper hle (by simp [IA]) (by simp [IA]) hnot
    rw [finrank_ker_coord 0] at hbound; exact hbound
  let IL : Submodule ℂ P407 := LinearMap.ker (CommAssocSpace.coord 1)
  have hILAb : IsLieAbelian bracket IL := fun x hx y hy ↦ by
    have hx1 : x.val 1 = 0 := hx; have hy1 : y.val 1 = 0 := hy
    apply ext_val4 <;> simp [bracket, hx1, hy1]
  exact invariants_of_poisson_bound hdim hmul hbr hI hAb (finrank_ker_coord_pair (by decide))
    ha_ub hIA hIAAb (finrank_ker_coord 0)
    (isLieIdeal_ker_coord_of isPoissonBracket 1 (fun x y ↦ by simp [bracket])) hILAb
    (finrank_ker_coord 1)

end P407

namespace P408

/-- Associative multiplication `e₁ · e₁ = e₄, e₂ · e₂ = e₄` of `P408`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 3 + diagDyad 1 3

/-- Commutativity of `P408.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  (apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]); ring

/-- Associativity of `P408.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  (apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]); ring

end P408

/-- The 4-dimensional nilpotent complex Poisson algebra `P408`
(`e₁ · e₁ = e₄`, `e₂ · e₂ = e₄`, `[e₁, e₃] = e₄`). -/
abbrev P408 : Type := CommAssocSpace P408.mul P408.mul_comm P408.mul_assoc

namespace P408

/-- Poisson bracket `[e₁, e₃] = e₄` on `P408`. -/
def bracket : P408 →ₗ[ℂ] P408 →ₗ[ℂ] P408 :=
  CommAssocSpace.liftBil (skewDyad 0 2 3)

/-- `P408.bracket` is a valid Poisson bracket on `P408`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine isPoissonBracket_of_spanE4 (fun x ↦ ?_) (fun x y i hi ↦ ?_) (fun u v hu ↦ ?_)
    (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · fin_cases i
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · exact absurd rfl hi
  · refine ⟨by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [mul, diagDyad_apply, hu 0 (by decide), hu 1 (by decide)]⟩
  · apply ext_fin4 <;> simp [mul, skewDyad_apply]

/-- The maximal abelian dimension invariants of `P408` are `(2, 2, 3, 3, 3, 3)`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P408 = 3 ∧ betaA ℂ P408 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  refine invariants_sq_add_sq_common (fun x y ↦ by simp [mul]) (fun x y i hi ↦ ?_)
    isPoissonBracket (fun x y ↦ by simp [bracket]) (fun x y ↦ by simp [bracket]) ?_ ?_ ?_ ?_
  · fin_cases i <;> first | exact absurd rfl hi | simp [mul]
  · intro h; have h3 := congrArg (fun v : P408 ↦ v.val 3) h; simp [bracket] at h3
  · intro h; have h3 := congrArg (fun v : P408 ↦ v.val 3) h; simp [bracket] at h3
  · rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, hy1⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy0 hy1
    exact ⟨by apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx0, hx1, hy0, hy1]),
      by apply ext_val4 <;> simp [bracket, hx0, hy0]⟩
  · intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val4 <;> simp [bracket, hx0, hy0]

end P408

namespace P409

/-- Associative multiplication `e₁ · e₁ = e₄, e₂ · e₂ = -e₄` of `P409`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 3 - diagDyad 1 3

/-- Commutativity of `P409.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  (apply ext_fin4 <;>
    simp only [mul, LinearMap.sub_apply, Pi.sub_apply, diagDyad_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]); ring

/-- Associativity of `P409.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  (apply ext_fin4 <;>
    simp only [mul, LinearMap.sub_apply, Pi.sub_apply, diagDyad_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]); ring

end P409

/-- The 4-dimensional nilpotent complex Poisson algebra `P409`
(`e₁ · e₁ = e₄`, `e₂ · e₂ = -e₄`, `[e₁, e₃] = e₄`, `[e₂, e₃] = e₄`). -/
abbrev P409 : Type := CommAssocSpace P409.mul P409.mul_comm P409.mul_assoc

namespace P409

/-- Poisson bracket `[e₁, e₃] = e₄, [e₂, e₃] = e₄` on `P409`. -/
def bracket : P409 →ₗ[ℂ] P409 →ₗ[ℂ] P409 :=
  CommAssocSpace.liftBil (skewDyad 0 2 3 + skewDyad 1 2 3)

/-- `P409.bracket` is a valid Poisson bracket on `P409`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine isPoissonBracket_of_spanE4 (fun x ↦ ?_) (fun x y i hi ↦ ?_) (fun u v hu ↦ ?_)
    (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [LinearMap.add_apply, Pi.add_apply, skewDyad_apply, Pi.zero_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;> ring
  · fin_cases i
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · exact absurd rfl hi
  · refine ⟨by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 1 (by decide),
        hu 2 (by decide)],
      by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 1 (by decide),
        hu 2 (by decide)],
      by apply ext_fin4 <;> simp [mul, diagDyad_apply, hu 0 (by decide), hu 1 (by decide)]⟩
  · apply ext_fin4 <;> simp [mul, skewDyad_apply]

/-- All six maximal abelian dimension invariants of `P409` equal `3`. -/
theorem invariants :
    alpha ℂ bracket = 3 ∧ beta ℂ bracket = 3 ∧ alphaA ℂ P409 = 3 ∧ betaA ℂ P409 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hdim : Module.finrank ℂ P409 = 3 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P409) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P409 ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  have hbr : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P409 ↦ v.val 3) h; simp [bracket] at h3
  let I : Submodule ℂ P409 := LinearMap.ker (CommAssocSpace.coord 0 + CommAssocSpace.coord 1)
  have hI : IsIdeal bracket I := by
    rw [isIdeal_iff_of_isPoissonBracket isPoissonBracket]
    intro x _ y; refine ⟨?_, ?_⟩
    · change (x * y).val 0 + (x * y).val 1 = 0; rw [CommAssocSpace.mul_val]; simp [mul]
    · change (bracket x y).val 0 + (bracket x y).val 1 = 0; simp [bracket]
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx' : x.val 0 = -x.val 1 := eq_neg_of_add_eq_zero_left hx
    have hy' : y.val 0 = -y.val 1 := eq_neg_of_add_eq_zero_left hy
    refine ⟨?_, ?_⟩
    · apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx', hy'])
    · apply ext_val4
      · simp [bracket]
      · simp [bracket]
      · simp [bracket]
      · rw [CommAssocSpace.zero_val, Pi.zero_apply]
        simp [bracket, hx', hy']
  have hIdim : Module.finrank ℂ I = 3 := by
    rw [finrank_ker_func (v := CommAssocSpace.basis 0) (by simp), finrank_commAssoc_fin]
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb hIdim

end P409

namespace P410

/-- Associative multiplication `e₁ · e₂ = e₄, e₃ · e₃ = e₄` of `P410`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  symDyad 0 1 3 + diagDyad 2 3

/-- Commutativity of `P410.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  (apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, symDyad_apply, diagDyad_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

/-- Associativity of `P410.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  (apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, symDyad_apply, diagDyad_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

end P410

/-- The 4-dimensional nilpotent complex Poisson algebra family `P410`
(`e₁ · e₂ = e₄`, `e₃ · e₃ = e₄`, `[e₁, e₃] = e₄`, `[e₂, e₃] = p e₄`). -/
abbrev P410 : Type := CommAssocSpace P410.mul P410.mul_comm P410.mul_assoc

namespace P410

/-- Parametric Poisson bracket `[e₁, e₃] = e₄, [e₂, e₃] = p e₄` on `P410`. -/
def bracket (p : ℂ) : P410 →ₗ[ℂ] P410 →ₗ[ℂ] P410 :=
  CommAssocSpace.liftBil (skewDyad 0 2 3 + p • skewDyad 1 2 3)

/-- `P410.bracket p` is a valid Poisson bracket on `P410` for every `p : ℂ`. -/
theorem isPoissonBracket (p : ℂ) : IsPoissonBracket (bracket p) := by
  refine isPoissonBracket_of_spanE4 (fun x ↦ ?_) (fun x y i hi ↦ ?_) (fun u v hu ↦ ?_)
    (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  · fin_cases i
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · exact absurd rfl hi
  · refine ⟨by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 1 (by decide),
        hu 2 (by decide)],
      by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 1 (by decide),
        hu 2 (by decide)],
      by apply ext_fin4 <;> simp [mul, symDyad_apply, diagDyad_apply, hu 0 (by decide),
        hu 1 (by decide), hu 2 (by decide)]⟩
  · apply ext_fin4 <;> simp [mul, skewDyad_apply]

private lemma alphaA_le_two : alphaA ℂ P410 ≤ 2 := by
  obtain ⟨A, hAAb, hAfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA ℂ (P := P410)
  rw [← hAfin]
  let π : P410 →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun x i ↦ x.val i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W : Submodule ℂ (Fin 3 → ℂ) := A.map π
  have hW_bil : ∀ u ∈ W, ∀ v ∈ W, u 0 * v 1 + u 1 * v 0 + u 2 * v 2 = 0 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy := congrArg (fun v : P410 ↦ v.val 3) (hAAb x hx y hy)
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val] at hxy
    change x.val 0 * y.val 1 + x.val 1 * y.val 0 + x.val 2 * y.val 2 = 0
    simpa [mul] using hxy
  have hW_le : Module.finrank ℂ W ≤ 1 := by
    by_contra hgt
    have hW2 : 2 ≤ Module.finrank ℂ W := by omega
    let φ : W →ₗ[ℂ] ℂ :=
      { toFun := fun w ↦ w.1 2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrng : Module.finrank ℂ (LinearMap.range φ) ≤ 1 :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_self])
    have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by omega
    have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos; omega
    obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hu2 : u.1 2 = 0 := hu_ker
    have hu_sq := hW_bil u.1 u.2 u.1 u.2
    rw [hu2, mul_zero, add_zero] at hu_sq
    have hu01 : u.1 0 = 0 ∨ u.1 1 = 0 := by
      have h2 : (2 : ℂ) * (u.1 0 * u.1 1) = 0 := by
        calc (2 : ℂ) * (u.1 0 * u.1 1) = u.1 0 * u.1 1 + u.1 1 * u.1 0 := by ring
          _ = 0 := hu_sq
      exact mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    have hfin3_pair_le : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
        ∀ S : Submodule ℂ (Fin 3 → ℂ),
          (∀ w ∈ S, w a = 0 ∧ w c = 0) → Module.finrank ℂ S ≤ 1 := by
      intro a b c hab hac hbc S hS
      let ψ : S →ₗ[ℂ] ℂ :=
        { toFun := fun w ↦ w.1 b
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective ψ := fun w₁ w₂ hw ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hia : i = a
        · rw [hia]; exact (hS w₁.1 w₁.2).1.trans (hS w₂.1 w₂.2).1.symm
        · by_cases hic : i = c
          · rw [hic]; exact (hS w₁.1 w₁.2).2.trans (hS w₂.1 w₂.2).2.symm
          · have hib : i = b := Fin.ext (by
              have hi := i.isLt; have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
              have h1 := Fin.val_ne_of_ne hab; have h2 := Fin.val_ne_of_ne hac
              have h3 := Fin.val_ne_of_ne hbc; have h4 := Fin.val_ne_of_ne hia
              have h5 := Fin.val_ne_of_ne hic; omega)
            rw [hib]; exact hw
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by rw [Module.finrank_self])
    rcases hu01 with hu0 | hu1
    · have hu1_ne : u.1 1 ≠ 0 := fun hu1 ↦ hu_ne <| Subtype.ext <| ext_fin3 hu0 hu1 hu2
      have hW_sub : ∀ w ∈ W, w 0 = 0 ∧ w 2 = 0 := fun w hw ↦ by
        have h0 := hW_bil u.1 u.2 w hw
        rw [hu0, hu2, zero_mul, zero_add, zero_mul, add_zero] at h0
        have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left hu1_ne
        have hsq := hW_bil w hw w hw
        rw [hw0, zero_mul, mul_zero, add_zero, zero_add] at hsq
        exact ⟨hw0, mul_self_eq_zero.mp hsq⟩
      have hW1 := hfin3_pair_le 0 1 2 (by decide) (by decide) (by decide) W hW_sub
      omega
    · have hu0_ne : u.1 0 ≠ 0 := fun hu0 ↦ hu_ne <| Subtype.ext <| ext_fin3 hu0 hu1 hu2
      have hW_sub : ∀ w ∈ W, w 1 = 0 ∧ w 2 = 0 := fun w hw ↦ by
        have h0 := hW_bil u.1 u.2 w hw
        rw [hu1, hu2, zero_mul, add_zero, zero_mul, add_zero] at h0
        have hw1 : w 1 = 0 := (mul_eq_zero.mp h0).resolve_left hu0_ne
        have hsq := hW_bil w hw w hw
        rw [hw1, mul_zero, zero_mul, add_zero, zero_add] at hsq
        exact ⟨hw1, mul_self_eq_zero.mp hsq⟩
      have hW1 := hfin3_pair_le 1 0 2 (by decide) (by decide) (by decide) W hW_sub
      omega
  have hrkA := LinearMap.finrank_range_add_finrank_ker (π.domRestrict A)
  have hrng_eq : LinearMap.range (π.domRestrict A) = W := by ext v; simp [W, Submodule.mem_map]
  let kerProj : LinearMap.ker (π.domRestrict A) →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x.1.1.val 3
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_inj : Function.Injective kerProj := fun x y hxy ↦ Subtype.ext <| Subtype.ext <| by
    have hx : π x.1.1 = 0 := x.2
    have hy : π y.1.1 = 0 := y.2
    apply ext_val4
    · exact (congrFun hx 0).trans (congrFun hy 0).symm
    · exact (congrFun hx 1).trans (congrFun hy 1).symm
    · exact (congrFun hx 2).trans (congrFun hy 2).symm
    · exact hxy
  have hker_le : Module.finrank ℂ (LinearMap.ker (π.domRestrict A)) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective hker_inj).trans (by rw [Module.finrank_self])
  rw [hrng_eq] at hrkA
  omega

/-- For every parameter `p : ℂ`, the maximal abelian dimension invariants of `P410` are
`(2, 2, 2, 2, 3, 3)`. -/
theorem invariants (p : ℂ) :
    alpha ℂ (bracket p) = 2 ∧ beta ℂ (bracket p) = 2 ∧ alphaA ℂ P410 = 2 ∧ betaA ℂ P410 = 2 ∧
      alphaL ℂ (bracket p) = 3 ∧ betaL ℂ (bracket p) = 3 := by
  have hdim : Module.finrank ℂ P410 = 4 := finrank_commAssoc_fin _ _ _
  have hbr : bracket p (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P410 ↦ v.val 3) h; simp [bracket] at h3
  let I : Submodule ℂ P410 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 1) (CommAssocSpace.coord 2))
  have hI : IsIdeal (bracket p) I := isIdeal_ker_coord_pair_of (isPoissonBracket p) 1 2
    (fun x y ↦ ⟨by rw [CommAssocSpace.mul_val]; simp [mul],
      by rw [CommAssocSpace.mul_val]; simp [mul]⟩)
    (fun x y ↦ ⟨by simp [bracket], by simp [bracket]⟩)
  have hAb : IsAbelian (bracket p) I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx1, hx2⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy1, hy2⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx1 hx2 hy1 hy2
    exact ⟨by apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx1, hx2, hy1, hy2]),
      by apply ext_val4 <;> simp [bracket, hx1, hx2, hy1, hy2]⟩
  let IL : Submodule ℂ P410 := LinearMap.ker (CommAssocSpace.coord 2)
  have hILAb : IsLieAbelian (bracket p) IL := fun x hx y hy ↦ by
    have hx2 : x.val 2 = 0 := hx; have hy2 : y.val 2 = 0 := hy
    apply ext_val4 <;> simp [bracket, hx2, hy2]
  exact invariants_222233 hdim hbr hI hAb (finrank_ker_coord_pair (by decide)) alphaA_le_two
    (isLieIdeal_ker_coord_of (isPoissonBracket p) 2 (fun x y ↦ by simp [bracket])) hILAb
    (finrank_ker_coord 2)

end P410

namespace P412

/-- Associative multiplication `e₁ · e₁ = e₂, e₁ · e₂ = e₄, e₃ · e₃ = e₄` of `P412`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 1 + symDyad 0 1 3 + diagDyad 2 3

/-- Commutativity of `P412.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Associativity of `P412.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

end P412

/-- The 4-dimensional nilpotent complex Poisson algebra `P412`
(`e₁ · e₁ = e₂`, `e₁ · e₂ = e₄`, `e₃ · e₃ = e₄`, `[e₁, e₃] = e₄`). -/
abbrev P412 : Type := CommAssocSpace P412.mul P412.mul_comm P412.mul_assoc

namespace P412

/-- Poisson bracket `[e₁, e₃] = e₄` on `P412`. -/
def bracket : P412 →ₗ[ℂ] P412 →ₗ[ℂ] P412 :=
  CommAssocSpace.liftBil (skewDyad 0 2 3)

/-- `P412.bracket` is a valid Poisson bracket on `P412`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine isPoissonBracket_of_spanE4 (fun x ↦ ?_) (fun x y i hi ↦ ?_) (fun u v hu ↦ ?_)
    (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · fin_cases i
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · exact absurd rfl hi
  · refine ⟨by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [mul, diagDyad_apply, symDyad_apply, hu 0 (by decide),
        hu 1 (by decide), hu 2 (by decide)]⟩
  · apply ext_fin4 <;> simp [mul, skewDyad_apply]

/-- The maximal abelian dimension invariants of `P412` are `(2, 2, 2, 2, 3, 3)`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P412 = 2 ∧ betaA ℂ P412 = 2 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hdim : Module.finrank ℂ P412 = 4 := finrank_commAssoc_fin _ _ _
  have hbr : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P412 ↦ v.val 3) h; simp [bracket] at h3
  let I : Submodule ℂ P412 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 2))
  have hI : IsIdeal bracket I := isIdeal_ker_coord_pair_of isPoissonBracket 0 2
    (fun x y ↦ ⟨by rw [CommAssocSpace.mul_val]; simp [mul],
      by rw [CommAssocSpace.mul_val]; simp [mul]⟩)
    (fun x y ↦ ⟨by simp [bracket], by simp [bracket]⟩)
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx2⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, hy2⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx2 hy0 hy2
    exact ⟨by apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx0, hx2, hy0, hy2]),
      by apply ext_val4 <;> simp [bracket, hx0, hx2, hy0, hy2]⟩
  have haA_ub : alphaA ℂ P412 ≤ 2 := by
    obtain ⟨A, hAAb, hAfin⟩ := exists_isAssocAbelian_finrank_eq_alphaA ℂ (P := P412)
    have hle : A ≤ I := fun x hx ↦ by
      have h1 := congrArg (fun v : P412 ↦ v.val 1) (hAAb x hx x hx)
      have h3 := congrArg (fun v : P412 ↦ v.val 3) (hAAb x hx x hx)
      simp only [CommAssocSpace.mul_val, CommAssocSpace.zero_val, Pi.zero_apply, mul,
        LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, zero_add, add_zero] at h1 h3
      have hx0 : x.val 0 = 0 := mul_self_eq_zero.mp h1
      rw [hx0, zero_mul, mul_zero, add_zero, zero_add] at h3
      have hx2 : x.val 2 = 0 := mul_self_eq_zero.mp h3
      exact (mem_ker_prod_iff _ _ x).mpr ⟨hx0, hx2⟩
    have hmono := Submodule.finrank_mono hle
    rw [hAfin, finrank_ker_coord_pair (by decide)] at hmono
    exact hmono
  let IL : Submodule ℂ P412 := LinearMap.ker (CommAssocSpace.coord 0)
  have hILAb : IsLieAbelian bracket IL := fun x hx y hy ↦ by
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val4 <;> simp [bracket, hx0, hy0]
  exact invariants_222233 hdim hbr hI hAb (finrank_ker_coord_pair (by decide)) haA_ub
    (isLieIdeal_ker_coord_of isPoissonBracket 0 (fun x y ↦ by simp [bracket])) hILAb
    (finrank_ker_coord 0)

/-- In `P412`, `alphaA < alphaL` and `betaA < betaL`. -/
theorem alphaA_lt_alphaL_and_betaA_lt_betaL :
    alphaA ℂ P412 < alphaL ℂ bracket ∧ betaA ℂ P412 < betaL ℂ bracket := by
  obtain ⟨_, _, haA, hbA, haL, hbL⟩ := invariants
  omega

end P412

namespace P414

/-- Associative multiplication `e₁ · e₁ = e₂, e₁ · e₂ = e₄` of `P414`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 1 + symDyad 0 1 3

/-- Commutativity of `P414.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Associativity of `P414.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

end P414

/-- The 4-dimensional nilpotent complex Poisson algebra `P414`
(`e₁ · e₁ = e₂`, `e₁ · e₂ = e₄`, `[e₁, e₃] = e₄`). -/
abbrev P414 : Type := CommAssocSpace P414.mul P414.mul_comm P414.mul_assoc

namespace P414

/-- Poisson bracket `[e₁, e₃] = e₄` on `P414`. -/
def bracket : P414 →ₗ[ℂ] P414 →ₗ[ℂ] P414 :=
  CommAssocSpace.liftBil (skewDyad 0 2 3)

/-- `P414.bracket` is a valid Poisson bracket on `P414`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine isPoissonBracket_of_spanE4 (fun x ↦ ?_) (fun x y i hi ↦ ?_) (fun u v hu ↦ ?_)
    (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  · fin_cases i
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · simp [skewDyad_apply]
    · exact absurd rfl hi
  · refine ⟨by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [skewDyad_apply, hu 0 (by decide), hu 2 (by decide)],
      by apply ext_fin4 <;> simp [mul, diagDyad_apply, symDyad_apply, hu 0 (by decide),
        hu 1 (by decide)]⟩
  · apply ext_fin4 <;> simp [mul, skewDyad_apply]

/-- All six maximal abelian dimension invariants of `P414` equal `3`. -/
theorem invariants :
    alpha ℂ bracket = 3 ∧ beta ℂ bracket = 3 ∧ alphaA ℂ P414 = 3 ∧ betaA ℂ P414 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hdim : Module.finrank ℂ P414 = 3 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 0 : P414) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h1 := congrArg (fun v : P414 ↦ v.val 1) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h1
    simp [mul] at h1
  have hbr : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P414 ↦ v.val 3) h; simp [bracket] at h3
  let I : Submodule ℂ P414 := LinearMap.ker (CommAssocSpace.coord 0)
  have hI : IsIdeal bracket I := isIdeal_ker_coord_of isPoissonBracket 0
    (fun x y ↦ by rw [CommAssocSpace.mul_val]; simp [mul]) (fun x y ↦ by simp [bracket])
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    exact ⟨by apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, hx0, hy0]),
      by apply ext_val4 <;> simp [bracket, hx0, hy0]⟩
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb (finrank_ker_coord 0)

end P414

namespace P415

/-- Associative multiplication `e₁ · e₁ = e₄, e₂ · e₂ = e₄` of `P415`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := P408.mul

/-- Commutativity of `P415.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := P408.mul_comm x y

/-- Associativity of `P415.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := P408.mul_assoc x y z

end P415

/-- The 4-dimensional nilpotent complex Poisson algebra `P415`
(`e₁ · e₁ = e₄`, `e₂ · e₂ = e₄`, `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`). -/
abbrev P415 : Type := CommAssocSpace P415.mul P415.mul_comm P415.mul_assoc

namespace P415

/-- Poisson bracket `[e₁, e₂] = e₃, [e₁, e₃] = e₄` on `P415`. -/
def bracket : P415 →ₗ[ℂ] P415 →ₗ[ℂ] P415 :=
  CommAssocSpace.liftBil (skewDyad 0 1 2 + skewDyad 0 2 3)

/-- `P415.bracket` is a valid Poisson bracket on `P415`. -/
theorem isPoissonBracket : IsPoissonBracket bracket := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [LinearMap.add_apply, Pi.add_apply, skewDyad_apply, Pi.zero_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;> ring
  · apply ext_fin4 <;>
      simp only [LinearMap.add_apply, Pi.add_apply, skewDyad_apply, Pi.zero_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;> ring
  · apply ext_fin4 <;>
      simp only [mul, P408.mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, skewDyad_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- The maximal abelian dimension invariants of `P415` are `(2, 2, 3, 3, 3, 3)`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P415 = 3 ∧ betaA ℂ P415 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  refine invariants_sq_add_sq_common (fun x y ↦ by simp [mul, P408.mul]) (fun x y i hi ↦ ?_)
    isPoissonBracket (fun x y ↦ by simp [bracket]) (fun x y ↦ by simp [bracket]) ?_ ?_ ?_ ?_
  · fin_cases i <;> first | exact absurd rfl hi | simp [mul, P408.mul]
  · intro h; have h3 := congrArg (fun v : P415 ↦ v.val 3) h; simp [bracket] at h3
  · intro h; have h3 := congrArg (fun v : P415 ↦ v.val 3) h; simp [bracket] at h3
  · rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, hy1⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy0 hy1
    exact ⟨by apply ext_val4 <;>
        (rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val]; simp [mul, P408.mul, hx0, hx1,
          hy0, hy1]),
      by apply ext_val4 <;> simp [bracket, hx0, hy0]⟩
  · intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val4 <;> simp [bracket, hx0, hy0]

end P415

end PoissonAlgebra

end Papers.arxiv_2405_05859
