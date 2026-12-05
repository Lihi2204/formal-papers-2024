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
# Four-Dimensional Nilpotent Complex Poisson Algebras (Second Half of Table 2)

Complete computations of nilpotency and all six maximal abelian dimension invariants `alpha`,
`beta`, `alphaA`, `betaA`, `alphaL`, and `betaL` for the remaining eight non-trivial compiled
4-dimensional nilpotent complex Poisson algebras in Table 2: `P416`, `P417`, `P418`, `P421` (for
every parameter `p : ℂ`), `P422`, `P425`, `P426Zero` (`p = 0`), and `P426` (`p ≠ 0`).

## Main declarations

- `PoissonAlgebra.P416` ($\mathcal{P}_{4,16}$): `(2, 2, 3, 3, 3, 3)` via `P416.invariants`
- `PoissonAlgebra.P417` ($\mathcal{P}_{4,17}$): `(3, 3, 3, 3, 3, 3)` via `P417.invariants`
- `PoissonAlgebra.P418` ($\mathcal{P}_{4,18}$): `(3, 3, 3, 3, 3, 3)` via `P418.invariants`
- `PoissonAlgebra.P421` ($\mathcal{P}_{4,21}^p$, all `p : ℂ`): `(3, 3, 3, 3, 3, 3)` via
  `P421.invariants`
- `PoissonAlgebra.P422` ($\mathcal{P}_{4,22}$): `(2, 2, 2, 2, 3, 3)` via `P422.invariants`
- `PoissonAlgebra.P425` ($\mathcal{P}_{4,25}$): `(3, 3, 3, 3, 3, 3)` via `P425.invariants`
- `PoissonAlgebra.P426Zero` ($\mathcal{P}_{4,26}^{p=0}$): `(3, 3, 3, 3, 3, 3)` via
  `P426Zero.invariants`
- `PoissonAlgebra.P426` ($\mathcal{P}_{4,26}^{p\neq 0}$): `(2, 2, 2, 2, 3, 3)` via
  `P426.invariants` (and `P426.equivZero`, `P426.invariants_zero` at `p = 0`)

## Source correspondence

- Table `\label{tab2}` (4-dimensional nilpotent complex Poisson algebras, entries
  $\mathcal{P}_{4,16}$–$\mathcal{P}_{4,18}$, $\mathcal{P}_{4,21}^p$, $\mathcal{P}_{4,22}$,
  $\mathcal{P}_{4,25}$, $\mathcal{P}_{4,26}^{p=0}$, $\mathcal{P}_{4,26}^{p\neq 0}$):
  `P416.invariants`, `P417.invariants`, `P418.invariants`, `P421.invariants`, `P422.invariants`,
  `P425.invariants`, `P426Zero.invariants`, `P426.invariants`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

namespace PoissonAlgebra

section Shared4BHelpers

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

private lemma isNilpotent_of_flag4
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    {B : CommAssocSpace m hcomm hassoc →ₗ[ℂ] CommAssocSpace m hcomm hassoc →ₗ[ℂ]
      CommAssocSpace m hcomm hassoc}
    (hPB : IsPoissonBracket B)
    (hm01 : ∀ x y : CommAssocSpace m hcomm hassoc, (x * y).val 0 = 0 ∧ (x * y).val 1 = 0)
    (hb01 : ∀ x y : CommAssocSpace m hcomm hassoc, (B x y).val 0 = 0 ∧ (B x y).val 1 = 0)
    (hm2 : ∀ x y : CommAssocSpace m hcomm hassoc,
      x.val 0 = 0 → x.val 1 = 0 → (x * y).val 2 = 0)
    (hb2 : ∀ x y : CommAssocSpace m hcomm hassoc,
      x.val 0 = 0 → x.val 1 = 0 → (B x y).val 2 = 0)
    (hm3 : ∀ x y : CommAssocSpace m hcomm hassoc,
      x.val 0 = 0 → x.val 1 = 0 → x.val 2 = 0 → x * y = 0)
    (hb3 : ∀ x y : CommAssocSpace m hcomm hassoc,
      x.val 0 = 0 → x.val 1 = 0 → x.val 2 = 0 → B x y = 0) :
    IsNilpotent B := by
  let S₁ : Submodule ℂ (CommAssocSpace m hcomm hassoc) :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))
  let S₂ : Submodule ℂ (CommAssocSpace m hcomm hassoc) :=
    S₁ ⊓ LinearMap.ker (CommAssocSpace.coord 2)
  refine ⟨3, ?_⟩
  rw [← lowerCentralSeries_def, eq_bot_iff]
  have h1 : lowerCentralSeries B 1 ≤ S₁ := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, lowerCentralSeries_succ_eq hPB 0]
    refine sup_le (Dialgebra.prodSubmodule_le_iff.mpr fun x _ y _ ↦ ?_)
      (Dialgebra.prodSubmodule_le_iff.mpr fun x _ y _ ↦ ?_)
    · rw [mulBil_apply]; exact (mem_ker_prod_iff _ _ _).mpr (hm01 x y)
    · exact (mem_ker_prod_iff _ _ _).mpr (hb01 x y)
  have h2 : lowerCentralSeries B 2 ≤ S₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, lowerCentralSeries_succ_eq hPB 1]
    refine sup_le ((Dialgebra.prodSubmodule_mono h1 le_rfl).trans
        (Dialgebra.prodSubmodule_le_iff.mpr fun x hx y _ ↦ ?_))
      ((Dialgebra.prodSubmodule_mono h1 le_rfl).trans
        (Dialgebra.prodSubmodule_le_iff.mpr fun x hx y _ ↦ ?_))
    · obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
      rw [mulBil_apply]
      exact ⟨(mem_ker_prod_iff _ _ _).mpr (hm01 x y), hm2 x y hx0 hx1⟩
    · obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
      exact ⟨(mem_ker_prod_iff _ _ _).mpr (hb01 x y), hb2 x y hx0 hx1⟩
  rw [show (3 : ℕ) = 2 + 1 from rfl, lowerCentralSeries_succ_eq hPB 2]
  refine sup_le ((Dialgebra.prodSubmodule_mono h2 le_rfl).trans
      (Dialgebra.prodSubmodule_le_iff.mpr fun x hx y _ ↦ ?_))
    ((Dialgebra.prodSubmodule_mono h2 le_rfl).trans
      (Dialgebra.prodSubmodule_le_iff.mpr fun x hx y _ ↦ ?_))
  · obtain ⟨hx01, hx2⟩ := hx
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx01
    rw [mulBil_apply, Submodule.mem_bot]
    exact hm3 x y hx0 hx1 hx2
  · obtain ⟨hx01, hx2⟩ := hx
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx01
    rw [Submodule.mem_bot]
    exact hb3 x y hx0 hx1 hx2

private lemma isPoissonBracket_filiform
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm012 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0 ∧ m x y 2 = 0)
    (hm_kill : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0) :
    IsPoissonBracket (CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc)
      (skewDyad 0 1 2 + skewDyad 0 2 3)) := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · apply ext_fin4 <;>
      simp only [LinearMap.add_apply, Pi.add_apply, skewDyad_apply, Pi.zero_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;> ring
  · apply ext_fin4 <;>
      simp only [LinearMap.add_apply, Pi.add_apply, skewDyad_apply, Pi.zero_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte] <;> ring
  · obtain ⟨hm0, hm1, hm2⟩ := hm012 x y
    have hkill1 : m (skewDyad 0 1 2 x z + skewDyad 0 2 3 x z) y = 0 :=
      hm_kill _ y (by simp) (by simp)
    have hkill2 : m x (skewDyad 0 1 2 y z + skewDyad 0 2 3 y z) = 0 := by
      rw [hcomm]; exact hm_kill _ x (by simp) (by simp)
    change (skewDyad 0 1 2 (m x y) z + skewDyad 0 2 3 (m x y) z) =
      m (skewDyad 0 1 2 x z + skewDyad 0 2 3 x z) y + m x (skewDyad 0 1 2 y z + skewDyad 0 2 3 y z)
    rw [hkill1, hkill2, add_zero]
    apply ext_fin4 <;> simp [hm0, hm1, hm2]

private lemma isNilpotent_filiform
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm012 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0 ∧ m x y 2 = 0)
    (hm_kill : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0) :
    IsNilpotent (CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc)
      (skewDyad 0 1 2 + skewDyad 0 2 3)) :=
  isNilpotent_of_flag4 (isPoissonBracket_filiform hm012 hm_kill)
    (fun x y ↦ ⟨(hm012 x.val y.val).1, (hm012 x.val y.val).2.1⟩)
    (fun x y ↦ ⟨by simp, by simp⟩)
    (fun x y _ _ ↦ (hm012 x.val y.val).2.2)
    (fun x y hx0 hx1 ↦ by simp [hx0, hx1])
    (fun x y hx0 hx1 _ ↦ CommAssocSpace.ext (hm_kill x.val y.val hx0 hx1))
    (fun x y hx0 hx1 hx2 ↦ by apply ext_val4 <;> simp [hx0, hx1, hx2])

private lemma invariants_filiform_coord0
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm012 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0 ∧ m x y 2 = 0)
    (hm_kill0 : ∀ x y : Fin 4 → ℂ, x 0 = 0 → y 0 = 0 → m x y = 0)
    (hm_kill01 : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0)
    {x₁ y₁ : CommAssocSpace m hcomm hassoc} (hmul : x₁ * y₁ ≠ 0) :
    let B := CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc)
      (skewDyad 0 1 2 + skewDyad 0 2 3)
    alpha ℂ B = 3 ∧ beta ℂ B = 3 ∧ alphaA ℂ (CommAssocSpace m hcomm hassoc) = 3 ∧
      betaA ℂ (CommAssocSpace m hcomm hassoc) = 3 ∧ alphaL ℂ B = 3 ∧ betaL ℂ B = 3 := by
  intro B
  have hPB : IsPoissonBracket B := isPoissonBracket_filiform hm012 hm_kill01
  have hdim : Module.finrank ℂ (CommAssocSpace m hcomm hassoc) = 3 + 1 :=
    finrank_commAssoc_fin _ _ _
  have hbr : B (CommAssocSpace.basis 0) (CommAssocSpace.basis 1) ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : CommAssocSpace m hcomm hassoc ↦ v.val 2) h
    simp [B] at h2
  have hI : IsIdeal B (LinearMap.ker (CommAssocSpace.coord 0)) :=
    isIdeal_ker_coord_of hPB 0 (fun x y ↦ (hm012 x.val y.val).1) (fun _ _ ↦ by simp [B])
  have hAb : IsAbelian B (LinearMap.ker (CommAssocSpace.coord 0)) := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    exact ⟨CommAssocSpace.ext (hm_kill0 x.val y.val hx0 hy0),
      by apply ext_val4 <;> simp [B, hx0, hy0]⟩
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb (finrank_ker_coord 0)

private lemma isPoissonBracket_skew012
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm01 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0)
    (hm_kill : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0) :
    IsPoissonBracket (CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc)
      (skewDyad 0 1 2)) := by
  refine CommAssocSpace.isPoissonBracket_liftBil (fun x ↦ ?_) (fun x y z ↦ ?_) (fun x y z ↦ ?_)
  · (apply ext_fin4 <;>
      simp only [skewDyad_apply, Pi.zero_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring
  · apply ext_fin4 <;>
      simp only [Pi.add_apply, Pi.zero_apply, skewDyad_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] <;> ring
  · obtain ⟨hm0, hm1⟩ := hm01 x y
    have hkill1 : m (skewDyad 0 1 2 x z) y = 0 := hm_kill _ y (by simp) (by simp)
    have hkill2 : m x (skewDyad 0 1 2 y z) = 0 := by
      rw [hcomm]; exact hm_kill _ x (by simp) (by simp)
    rw [hkill1, hkill2, add_zero]
    apply ext_fin4 <;> simp [hm0, hm1]

private lemma isNilpotent_skew012
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm01 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0)
    (hm_kill : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0) :
    IsNilpotent (CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc)
      (skewDyad 0 1 2)) :=
  isNilpotent_of_flag4 (isPoissonBracket_skew012 hm01 hm_kill)
    (fun x y ↦ hm01 x.val y.val)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun x y hx0 hx1 ↦ by rw [CommAssocSpace.mul_val, hm_kill x.val y.val hx0 hx1]; rfl)
    (fun _ _ hx0 hx1 ↦ by simp [hx0, hx1])
    (fun x y hx0 hx1 _ ↦ CommAssocSpace.ext (hm_kill x.val y.val hx0 hx1))
    (fun _ _ hx0 hx1 _ ↦ by apply ext_val4 <;> simp [hx0, hx1])

private lemma invariants_skew012_coord0
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm01 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0)
    (hm_kill0 : ∀ x y : Fin 4 → ℂ, x 0 = 0 → y 0 = 0 → m x y = 0)
    (hm_kill01 : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0)
    {x₁ y₁ : CommAssocSpace m hcomm hassoc} (hmul : x₁ * y₁ ≠ 0) :
    let B := CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc) (skewDyad 0 1 2)
    alpha ℂ B = 3 ∧ beta ℂ B = 3 ∧ alphaA ℂ (CommAssocSpace m hcomm hassoc) = 3 ∧
      betaA ℂ (CommAssocSpace m hcomm hassoc) = 3 ∧ alphaL ℂ B = 3 ∧ betaL ℂ B = 3 := by
  intro B
  have hPB : IsPoissonBracket B := isPoissonBracket_skew012 hm01 hm_kill01
  have hdim : Module.finrank ℂ (CommAssocSpace m hcomm hassoc) = 3 + 1 :=
    finrank_commAssoc_fin _ _ _
  have hbr : B (CommAssocSpace.basis 0) (CommAssocSpace.basis 1) ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : CommAssocSpace m hcomm hassoc ↦ v.val 2) h
    simp [B] at h2
  have hI : IsIdeal B (LinearMap.ker (CommAssocSpace.coord 0)) :=
    isIdeal_ker_coord_of hPB 0 (fun x y ↦ (hm01 x.val y.val).1) (fun _ _ ↦ by simp [B])
  have hAb : IsAbelian B (LinearMap.ker (CommAssocSpace.coord 0)) := by
    rw [isAbelian_iff]; intro x hx y hy
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    exact ⟨CommAssocSpace.ext (hm_kill0 x.val y.val hx0 hy0),
      by apply ext_val4 <;> simp [B, hx0, hy0]⟩
  exact invariants_of_codim_one_ideal hdim hmul hbr hI hAb (finrank_ker_coord 0)

private lemma invariants_skew012_222233
    {m : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    {hcomm : ∀ x y : Fin 4 → ℂ, m x y = m y x}
    {hassoc : ∀ x y z : Fin 4 → ℂ, m (m x y) z = m x (m y z)}
    (hm01 : ∀ x y : Fin 4 → ℂ, m x y 0 = 0 ∧ m x y 1 = 0)
    (hm_kill : ∀ x y : Fin 4 → ℂ, x 0 = 0 → x 1 = 0 → m x y = 0)
    (hsq : ∀ x : CommAssocSpace m hcomm hassoc, x * x = 0 → x.val 0 = 0 ∧ x.val 1 = 0) :
    let B := CommAssocSpace.liftBil (m := m) (hcomm := hcomm) (hassoc := hassoc) (skewDyad 0 1 2)
    alpha ℂ B = 2 ∧ beta ℂ B = 2 ∧ alphaA ℂ (CommAssocSpace m hcomm hassoc) = 2 ∧
      betaA ℂ (CommAssocSpace m hcomm hassoc) = 2 ∧ alphaL ℂ B = 3 ∧ betaL ℂ B = 3 := by
  intro B
  have hPB : IsPoissonBracket B := isPoissonBracket_skew012 hm01 hm_kill
  have hdim : Module.finrank ℂ (CommAssocSpace m hcomm hassoc) = 4 := finrank_commAssoc_fin _ _ _
  have hbr : B (CommAssocSpace.basis 0) (CommAssocSpace.basis 1) ≠ 0 := by
    intro h
    have h2 := congrArg (fun v : CommAssocSpace m hcomm hassoc ↦ v.val 2) h
    simp [B] at h2
  let I : Submodule ℂ (CommAssocSpace m hcomm hassoc) :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))
  have hI : IsIdeal B I := isIdeal_ker_coord_pair_of hPB 0 1
    (fun x y ↦ hm01 x.val y.val) (fun _ _ ↦ ⟨by simp [B], by simp [B]⟩)
  have hAb : IsAbelian B I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, _⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy0
    exact ⟨CommAssocSpace.ext (hm_kill x.val y.val hx0 hx1),
      by apply ext_val4 <;> simp [B, hx0, hy0]⟩
  have hIdim : Module.finrank ℂ I = 2 := finrank_ker_coord_pair (by decide)
  have haA_ub : alphaA ℂ (CommAssocSpace m hcomm hassoc) ≤ 2 := by
    obtain ⟨A, hAAb, hAfin⟩ :=
      exists_isAssocAbelian_finrank_eq_alphaA ℂ (P := CommAssocSpace m hcomm hassoc)
    have hle : A ≤ I := fun x hx ↦ (mem_ker_prod_iff _ _ x).mpr (hsq x (hAAb x hx x hx))
    have hmono := Submodule.finrank_mono hle
    rw [hAfin, hIdim] at hmono
    exact hmono
  let IL : Submodule ℂ (CommAssocSpace m hcomm hassoc) := LinearMap.ker (CommAssocSpace.coord 0)
  have hIL : IsLieIdeal B IL := isLieIdeal_ker_coord_of hPB 0 (fun _ _ ↦ by simp [B])
  have hILAb : IsLieAbelian B IL := fun x hx y hy ↦ by
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val4 <;> simp [B, hx0, hy0]
  have hILdim : Module.finrank ℂ IL = 3 := finrank_ker_coord 0
  have hb : 2 ≤ beta ℂ B := hIdim ▸ finrank_le_beta ℂ hI hAb
  have hbL : 3 ≤ betaL ℂ B := hILdim ▸ finrank_le_betaL ℂ hIL hILAb
  have haL : alphaL ℂ B ≤ 3 := by
    have h := alphaL_le_pred_of_bracket_ne_zero (F := ℂ) hbr; omega
  have h1 := beta_le_alpha ℂ B
  have h2 := alpha_le_alphaA ℂ B
  have h3 := beta_le_betaA ℂ B
  have h4 := betaA_le_alphaA ℂ (P := CommAssocSpace m hcomm hassoc)
  have h5 := betaL_le_alphaL ℂ B
  omega

end Shared4BHelpers

/-! ### Table 2 (continued): 4-dimensional nilpotent complex Poisson algebras -/

namespace P416

/-- Associative multiplication `e₂ · e₂ = e₄` of `P416`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := diagDyad 1 3

/-- Commutativity of `P416.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  (apply ext_fin4 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

/-- Associativity of `P416.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  (apply ext_fin4 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

private lemma mul_zero_one_two (x y : Fin 4 → ℂ) : mul x y 0 = 0 ∧ mul x y 1 = 0 ∧ mul x y 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private lemma mul_kill (x y : Fin 4 → ℂ) (_ : x 0 = 0) (hx1 : x 1 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx1]

end P416

/-- The 4-dimensional nilpotent complex Poisson algebra `P416`
(`e₂ · e₂ = e₄`, `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`). -/
abbrev P416 : Type := CommAssocSpace P416.mul P416.mul_comm P416.mul_assoc

namespace P416

/-- Poisson bracket `[e₁, e₂] = e₃, [e₁, e₃] = e₄` on `P416`. -/
def bracket : P416 →ₗ[ℂ] P416 →ₗ[ℂ] P416 :=
  CommAssocSpace.liftBil (skewDyad 0 1 2 + skewDyad 0 2 3)

/-- `P416.bracket` is a valid Poisson bracket on `P416`. -/
theorem isPoissonBracket : IsPoissonBracket bracket :=
  isPoissonBracket_filiform mul_zero_one_two mul_kill

/-- `P416` is a nilpotent Poisson algebra. -/
theorem isNilpotent : IsNilpotent bracket :=
  isNilpotent_filiform mul_zero_one_two mul_kill

/-- The maximal abelian dimension invariants of `P416` are `(2, 2, 3, 3, 3, 3)`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P416 = 3 ∧ betaA ℂ P416 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hdim : Module.finrank ℂ P416 = 3 + 1 := finrank_commAssoc_fin _ _ _
  have hmul : (CommAssocSpace.basis 1 : P416) * CommAssocSpace.basis 1 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P416 ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  have hbr01 : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 1) ≠ 0 := by
    intro h; have h2 := congrArg (fun v : P416 ↦ v.val 2) h; simp [bracket] at h2
  have hbr02 : bracket (CommAssocSpace.basis 0) (CommAssocSpace.basis 2) ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P416 ↦ v.val 3) h; simp [bracket] at h3
  let I : Submodule ℂ P416 :=
    LinearMap.ker (LinearMap.prod (CommAssocSpace.coord 0) (CommAssocSpace.coord 1))
  have hI : IsIdeal bracket I := isIdeal_ker_coord_pair_of isPoissonBracket 0 1
    (fun _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ ↦ ⟨by simp [bracket], by simp [bracket]⟩)
  have hAb : IsAbelian bracket I := by
    rw [isAbelian_iff]; intro x hx y hy
    obtain ⟨hx0, hx1⟩ := (mem_ker_prod_iff _ _ x).mp hx
    obtain ⟨hy0, _⟩ := (mem_ker_prod_iff _ _ y).mp hy
    rw [CommAssocSpace.coord_apply] at hx0 hx1 hy0
    exact ⟨CommAssocSpace.ext (mul_kill x.val y.val hx0 hx1),
      by apply ext_val4 <;> simp [bracket, hx0, hy0]⟩
  let IA : Submodule ℂ P416 := LinearMap.ker (CommAssocSpace.coord 1)
  have hIA : IsAssocIdeal IA := fun _ _ _ ↦ rfl
  have hIAAb : IsAssocAbelian IA := fun x hx y _ ↦
    CommAssocSpace.ext (by apply ext_fin4 <;> simp [mul, show x.val 1 = 0 from hx])
  have ha_ub : ∀ A : Submodule ℂ P416, IsAbelian bracket A → Module.finrank ℂ A ≤ 2 := by
    intro A hAAb
    rw [isAbelian_iff] at hAAb
    have hle : A ≤ IA := fun x hx ↦ by
      change x.val 1 = 0
      simpa [mul] using congrArg (fun v : P416 ↦ v.val 3) ((hAAb x hx x hx).1)
    have hnot : ¬ ((CommAssocSpace.basis 0 : P416) ∈ A ∧
        (CommAssocSpace.basis 2 : P416) ∈ A) := fun ⟨h0, h2⟩ ↦ hbr02 (hAAb _ h0 _ h2).2
    have hbound := finrank_le_pred_of_le_proper hle (by simp [IA]) (by simp [IA]) hnot
    rw [finrank_ker_coord 1] at hbound; exact hbound
  let IL : Submodule ℂ P416 := LinearMap.ker (CommAssocSpace.coord 0)
  have hILAb : IsLieAbelian bracket IL := fun x hx y hy ↦ by
    have hx0 : x.val 0 = 0 := hx; have hy0 : y.val 0 = 0 := hy
    apply ext_val4 <;> simp [bracket, hx0, hy0]
  exact invariants_of_poisson_bound hdim hmul hbr01 hI hAb (finrank_ker_coord_pair (by decide))
    ha_ub hIA hIAAb (finrank_ker_coord 1)
    (isLieIdeal_ker_coord_of isPoissonBracket 0 (fun _ _ ↦ by simp [bracket])) hILAb
    (finrank_ker_coord 0)

end P416

namespace P417

/-- Associative multiplication `e₁ · e₁ = e₄` of `P417`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := diagDyad 0 3

/-- Commutativity of `P417.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  (apply ext_fin4 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

/-- Associativity of `P417.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  (apply ext_fin4 <;> simp only [mul, diagDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

private lemma mul_zero_one_two (x y : Fin 4 → ℂ) : mul x y 0 = 0 ∧ mul x y 1 = 0 ∧ mul x y 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

private lemma mul_kill0 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx0]

end P417

/-- The 4-dimensional nilpotent complex Poisson algebra `P417`
(`e₁ · e₁ = e₄`, `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`). -/
abbrev P417 : Type := CommAssocSpace P417.mul P417.mul_comm P417.mul_assoc

namespace P417

/-- Poisson bracket `[e₁, e₂] = e₃, [e₁, e₃] = e₄` on `P417`. -/
def bracket : P417 →ₗ[ℂ] P417 →ₗ[ℂ] P417 :=
  CommAssocSpace.liftBil (skewDyad 0 1 2 + skewDyad 0 2 3)

/-- `P417.bracket` is a valid Poisson bracket on `P417`. -/
theorem isPoissonBracket : IsPoissonBracket bracket :=
  isPoissonBracket_filiform mul_zero_one_two (fun x y hx0 _ ↦ mul_kill0 x y hx0)

/-- `P417` is a nilpotent Poisson algebra. -/
theorem isNilpotent : IsNilpotent bracket :=
  isNilpotent_filiform mul_zero_one_two (fun x y hx0 _ ↦ mul_kill0 x y hx0)

/-- All six maximal abelian dimension invariants of `P417` equal `3`. -/
theorem invariants :
    alpha ℂ bracket = 3 ∧ beta ℂ bracket = 3 ∧ alphaA ℂ P417 = 3 ∧ betaA ℂ P417 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hmul : (CommAssocSpace.basis 0 : P417) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P417 ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  exact invariants_filiform_coord0 mul_zero_one_two
    (fun x y hx0 _ ↦ mul_kill0 x y hx0) (fun x y hx0 _ ↦ mul_kill0 x y hx0) hmul

end P417

namespace P418

/-- Associative multiplication `e₁ · e₂ = e₄` of `P418`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := symDyad 0 1 3

/-- Commutativity of `P418.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  (apply ext_fin4 <;>
    simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

/-- Associativity of `P418.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  (apply ext_fin4 <;>
    simp only [mul, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]); ring

private lemma mul_zero_one_two (x y : Fin 4 → ℂ) : mul x y 0 = 0 ∧ mul x y 1 = 0 ∧ mul x y 2 = 0 :=
  ⟨by simp [mul], by simp [mul], by simp [mul]⟩

private lemma mul_kill0 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hy0 : y 0 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx0, hy0]

private lemma mul_kill01 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx0, hx1]

end P418

/-- The 4-dimensional nilpotent complex Poisson algebra `P418`
(`e₁ · e₂ = e₄`, `[e₁, e₂] = e₃`, `[e₁, e₃] = e₄`). -/
abbrev P418 : Type := CommAssocSpace P418.mul P418.mul_comm P418.mul_assoc

namespace P418

/-- Poisson bracket `[e₁, e₂] = e₃, [e₁, e₃] = e₄` on `P418`. -/
def bracket : P418 →ₗ[ℂ] P418 →ₗ[ℂ] P418 :=
  CommAssocSpace.liftBil (skewDyad 0 1 2 + skewDyad 0 2 3)

/-- `P418.bracket` is a valid Poisson bracket on `P418`. -/
theorem isPoissonBracket : IsPoissonBracket bracket :=
  isPoissonBracket_filiform mul_zero_one_two mul_kill01

/-- `P418` is a nilpotent Poisson algebra. -/
theorem isNilpotent : IsNilpotent bracket :=
  isNilpotent_filiform mul_zero_one_two mul_kill01

/-- All six maximal abelian dimension invariants of `P418` equal `3`. -/
theorem invariants :
    alpha ℂ bracket = 3 ∧ beta ℂ bracket = 3 ∧ alphaA ℂ P418 = 3 ∧ betaA ℂ P418 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hmul : (CommAssocSpace.basis 0 : P418) * CommAssocSpace.basis 1 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P418 ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val] at h3
    repeat rw [CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  exact invariants_filiform_coord0 mul_zero_one_two mul_kill0 mul_kill01 hmul

end P418

namespace P421

/-- Parametric associative multiplication `e₁ · e₁ = e₄, e₁ · e₂ = p e₃` of `P421 p`. -/
def mul (p : ℂ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 3 + p • symDyad 0 1 2

/-- Commutativity of `P421.mul p`. -/
lemma mul_comm (p : ℂ) (x y : Fin 4 → ℂ) : mul p x y = mul p y x := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, diagDyad_apply, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Associativity of `P421.mul p`. -/
lemma mul_assoc (p : ℂ) (x y z : Fin 4 → ℂ) : mul p (mul p x y) z = mul p x (mul p y z) := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, diagDyad_apply, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

private lemma mul_zero_one (p : ℂ) (x y : Fin 4 → ℂ) : mul p x y 0 = 0 ∧ mul p x y 1 = 0 :=
  ⟨by simp [mul], by simp [mul]⟩

private lemma mul_kill0 (p : ℂ) (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    mul p x y = 0 := by apply ext_fin4 <;> simp [mul, hx0, hy0]

private lemma mul_kill01 (p : ℂ) (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    mul p x y = 0 := by apply ext_fin4 <;> simp [mul, hx0, hx1]

end P421

/-- The 4-dimensional nilpotent complex Poisson algebra family `P421 p`
(`e₁ · e₁ = e₄`, `e₁ · e₂ = p e₃`, `[e₁, e₂] = e₃`). -/
abbrev P421 (p : ℂ) : Type := CommAssocSpace (P421.mul p) (P421.mul_comm p) (P421.mul_assoc p)

namespace P421

/-- Poisson bracket `[e₁, e₂] = e₃` on `P421 p`. -/
def bracket (p : ℂ) : P421 p →ₗ[ℂ] P421 p →ₗ[ℂ] P421 p :=
  CommAssocSpace.liftBil (skewDyad 0 1 2)

/-- `P421.bracket p` is a valid Poisson bracket on `P421 p` for every `p : ℂ`. -/
theorem isPoissonBracket (p : ℂ) : IsPoissonBracket (bracket p) :=
  isPoissonBracket_skew012 (mul_zero_one p) (mul_kill01 p)

/-- `P421 p` is a nilpotent Poisson algebra for every `p : ℂ`. -/
theorem isNilpotent (p : ℂ) : IsNilpotent (bracket p) :=
  isNilpotent_skew012 (mul_zero_one p) (mul_kill01 p)

/-- For every parameter `p : ℂ`, all six maximal abelian dimension invariants of `P421 p` equal
`3`. -/
theorem invariants (p : ℂ) :
    alpha ℂ (bracket p) = 3 ∧ beta ℂ (bracket p) = 3 ∧ alphaA ℂ (P421 p) = 3 ∧
      betaA ℂ (P421 p) = 3 ∧ alphaL ℂ (bracket p) = 3 ∧ betaL ℂ (bracket p) = 3 := by
  have hmul : (CommAssocSpace.basis 0 : P421 p) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P421 p ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  exact invariants_skew012_coord0 (mul_zero_one p) (mul_kill0 p) (mul_kill01 p) hmul

end P421

namespace P422

/-- Associative multiplication `e₁ · e₁ = e₄, e₂ · e₂ = e₃` of `P422`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 3 + diagDyad 1 2

/-- Commutativity of `P422.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] <;> ring

/-- Associativity of `P422.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte] <;> ring

private lemma mul_zero_one (x y : Fin 4 → ℂ) : mul x y 0 = 0 ∧ mul x y 1 = 0 :=
  ⟨by simp [mul], by simp [mul]⟩

private lemma mul_kill01 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx0, hx1]

end P422

/-- The 4-dimensional nilpotent complex Poisson algebra `P422`
(`e₁ · e₁ = e₄`, `e₂ · e₂ = e₃`, `[e₁, e₂] = e₃`). -/
abbrev P422 : Type := CommAssocSpace P422.mul P422.mul_comm P422.mul_assoc

namespace P422

/-- Poisson bracket `[e₁, e₂] = e₃` on `P422`. -/
def bracket : P422 →ₗ[ℂ] P422 →ₗ[ℂ] P422 :=
  CommAssocSpace.liftBil (skewDyad 0 1 2)

/-- `P422.bracket` is a valid Poisson bracket on `P422`. -/
theorem isPoissonBracket : IsPoissonBracket bracket :=
  isPoissonBracket_skew012 mul_zero_one mul_kill01

/-- `P422` is a nilpotent Poisson algebra. -/
theorem isNilpotent : IsNilpotent bracket :=
  isNilpotent_skew012 mul_zero_one mul_kill01

/-- The maximal abelian dimension invariants of `P422` are `(2, 2, 2, 2, 3, 3)`. -/
theorem invariants :
    alpha ℂ bracket = 2 ∧ beta ℂ bracket = 2 ∧ alphaA ℂ P422 = 2 ∧ betaA ℂ P422 = 2 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  refine invariants_skew012_222233 mul_zero_one mul_kill01 fun (x : P422) hx ↦ ?_
  have h2 := congrArg (fun v : P422 ↦ v.val 2) hx
  have h3 := congrArg (fun v : P422 ↦ v.val 3) hx
  rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val] at h2 h3
  simp only [Pi.zero_apply, mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h2 h3
  exact ⟨mul_self_eq_zero.mp h3, mul_self_eq_zero.mp h2⟩

end P422

namespace P425

/-- Associative multiplication `e₁ · e₂ = e₄` of `P425`. -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) := symDyad 0 1 3

/-- Commutativity of `P425.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := P418.mul_comm x y

/-- Associativity of `P425.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := P418.mul_assoc x y z

private lemma mul_zero_one (x y : Fin 4 → ℂ) : mul x y 0 = 0 ∧ mul x y 1 = 0 :=
  ⟨by simp [mul], by simp [mul]⟩

private lemma mul_kill0 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hy0 : y 0 = 0) : mul x y = 0 :=
  P418.mul_kill0 x y hx0 hy0

private lemma mul_kill01 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) : mul x y = 0 :=
  P418.mul_kill01 x y hx0 hx1

end P425

/-- The 4-dimensional nilpotent complex Poisson algebra `P425`
(`e₁ · e₂ = e₄`, `[e₁, e₂] = e₃`). -/
abbrev P425 : Type := CommAssocSpace P425.mul P425.mul_comm P425.mul_assoc

namespace P425

/-- Poisson bracket `[e₁, e₂] = e₃` on `P425`. -/
def bracket : P425 →ₗ[ℂ] P425 →ₗ[ℂ] P425 :=
  CommAssocSpace.liftBil (skewDyad 0 1 2)

/-- `P425.bracket` is a valid Poisson bracket on `P425`. -/
theorem isPoissonBracket : IsPoissonBracket bracket :=
  isPoissonBracket_skew012 mul_zero_one mul_kill01

/-- `P425` is a nilpotent Poisson algebra. -/
theorem isNilpotent : IsNilpotent bracket :=
  isNilpotent_skew012 mul_zero_one mul_kill01

/-- All six maximal abelian dimension invariants of `P425` equal `3`. -/
theorem invariants :
    alpha ℂ bracket = 3 ∧ beta ℂ bracket = 3 ∧ alphaA ℂ P425 = 3 ∧ betaA ℂ P425 = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hmul : (CommAssocSpace.basis 0 : P425) * CommAssocSpace.basis 1 ≠ 0 := by
    intro h; have h3 := congrArg (fun v : P425 ↦ v.val 3) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val] at h3
    repeat rw [CommAssocSpace.basis_val_eq] at h3
    simp [mul] at h3
  exact invariants_skew012_coord0 mul_zero_one mul_kill0 mul_kill01 hmul

end P425

namespace P426Zero

/-- Associative multiplication `e₁ · e₁ = e₃, e₁ · e₂ = e₄` of `P426Zero` ($p = 0$). -/
def mul : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 2 + symDyad 0 1 3

/-- Commutativity of `P426Zero.mul`. -/
lemma mul_comm (x y : Fin 4 → ℂ) : mul x y = mul y x := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;> ring

/-- Associativity of `P426Zero.mul`. -/
lemma mul_assoc (x y z : Fin 4 → ℂ) : mul (mul x y) z = mul x (mul y z) := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, Pi.add_apply, diagDyad_apply, symDyad_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;> ring

private lemma mul_zero_one (x y : Fin 4 → ℂ) : mul x y 0 = 0 ∧ mul x y 1 = 0 :=
  ⟨by simp [mul], by simp [mul]⟩

private lemma mul_kill0 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hy0 : y 0 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx0, hy0]

private lemma mul_kill01 (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) : mul x y = 0 := by
  apply ext_fin4 <;> simp [mul, hx0, hx1]

end P426Zero

/-- The 4-dimensional nilpotent complex Poisson algebra `P426Zero` ($\mathcal{P}_{4,26}^{p=0}$:
`e₁ · e₁ = e₃`, `e₁ · e₂ = e₄`, `[e₁, e₂] = e₃`). -/
abbrev P426Zero : Type := CommAssocSpace P426Zero.mul P426Zero.mul_comm P426Zero.mul_assoc

namespace P426Zero

/-- Poisson bracket `[e₁, e₂] = e₃` on `P426Zero`. -/
def bracket : P426Zero →ₗ[ℂ] P426Zero →ₗ[ℂ] P426Zero :=
  CommAssocSpace.liftBil (skewDyad 0 1 2)

/-- `P426Zero.bracket` is a valid Poisson bracket on `P426Zero`. -/
theorem isPoissonBracket : IsPoissonBracket bracket :=
  isPoissonBracket_skew012 mul_zero_one mul_kill01

/-- `P426Zero` is a nilpotent Poisson algebra. -/
theorem isNilpotent : IsNilpotent bracket :=
  isNilpotent_skew012 mul_zero_one mul_kill01

/-- All six maximal abelian dimension invariants of `P426Zero` equal `3`. -/
theorem invariants :
    alpha ℂ bracket = 3 ∧ beta ℂ bracket = 3 ∧ alphaA ℂ P426Zero = 3 ∧ betaA ℂ P426Zero = 3 ∧
      alphaL ℂ bracket = 3 ∧ betaL ℂ bracket = 3 := by
  have hmul : (CommAssocSpace.basis 0 : P426Zero) * CommAssocSpace.basis 0 ≠ 0 := by
    intro h; have h2 := congrArg (fun v : P426Zero ↦ v.val 2) h
    rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val, CommAssocSpace.basis_val_eq] at h2
    simp [mul] at h2
  exact invariants_skew012_coord0 mul_zero_one mul_kill0 mul_kill01 hmul

end P426Zero

namespace P426

/-- Parametric associative multiplication `e₁ · e₁ = e₃, e₂ · e₂ = p e₃, e₁ · e₂ = e₄` of
`P426 p`. -/
def mul (p : ℂ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  diagDyad 0 2 + p • diagDyad 1 2 + symDyad 0 1 3

/-- Commutativity of `P426.mul p`. -/
lemma mul_comm (p : ℂ) (x y : Fin 4 → ℂ) : mul p x y = mul p y x := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, diagDyad_apply, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Associativity of `P426.mul p`. -/
lemma mul_assoc (p : ℂ) (x y z : Fin 4 → ℂ) : mul p (mul p x y) z = mul p x (mul p y z) := by
  apply ext_fin4 <;>
    simp only [mul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, diagDyad_apply, symDyad_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring

private lemma mul_zero_one (p : ℂ) (x y : Fin 4 → ℂ) : mul p x y 0 = 0 ∧ mul p x y 1 = 0 :=
  ⟨by simp [mul], by simp [mul]⟩

private lemma mul_kill01 (p : ℂ) (x y : Fin 4 → ℂ) (hx0 : x 0 = 0) (hx1 : x 1 = 0) :
    mul p x y = 0 := by apply ext_fin4 <;> simp [mul, hx0, hx1]

end P426

/-- The 4-dimensional nilpotent complex Poisson algebra family `P426 p`
(`e₁ · e₁ = e₃`, `e₂ · e₂ = p e₃`, `e₁ · e₂ = e₄`, `[e₁, e₂] = e₃`). -/
abbrev P426 (p : ℂ) : Type := CommAssocSpace (P426.mul p) (P426.mul_comm p) (P426.mul_assoc p)

namespace P426

/-- Poisson bracket `[e₁, e₂] = e₃` on `P426 p`. -/
def bracket (p : ℂ) : P426 p →ₗ[ℂ] P426 p →ₗ[ℂ] P426 p :=
  CommAssocSpace.liftBil (skewDyad 0 1 2)

/-- `P426.bracket p` is a valid Poisson bracket on `P426 p` for every `p : ℂ`. -/
theorem isPoissonBracket (p : ℂ) : IsPoissonBracket (bracket p) :=
  isPoissonBracket_skew012 (mul_zero_one p) (mul_kill01 p)

/-- `P426 p` is a nilpotent Poisson algebra for every `p : ℂ`. -/
theorem isNilpotent (p : ℂ) : IsNilpotent (bracket p) :=
  isNilpotent_skew012 (mul_zero_one p) (mul_kill01 p)

/-- Canonical coordinate-preserving Poisson equivalence between `P426 0` and `P426Zero`. -/
def equivZero : PoissonEquiv ℂ (bracket 0) P426Zero.bracket where
  toFun x := ⟨x.val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    apply ext_val4 <;>
      (rw [CommAssocSpace.mul_val, CommAssocSpace.mul_val]; simp [mul, P426Zero.mul])
  map_bracket' _ _ := rfl

/-- At `p = 0`, `P426 0` has maximal abelian dimension invariants `(3, 3, 3, 3, 3, 3)`. -/
theorem invariants_zero :
    alpha ℂ (bracket 0) = 3 ∧ beta ℂ (bracket 0) = 3 ∧ alphaA ℂ (P426 0) = 3 ∧
      betaA ℂ (P426 0) = 3 ∧ alphaL ℂ (bracket 0) = 3 ∧ betaL ℂ (bracket 0) = 3 := by
  rw [alpha_congr ℂ equivZero, beta_congr ℂ equivZero, alphaA_congr ℂ equivZero,
    betaA_congr ℂ equivZero, alphaL_congr ℂ equivZero, betaL_congr ℂ equivZero]
  exact P426Zero.invariants

/-- For `p ≠ 0`, the maximal abelian dimension invariants of `P426 p` are `(2, 2, 2, 2, 3, 3)`. -/
theorem invariants {p : ℂ} (hp : p ≠ 0) :
    alpha ℂ (bracket p) = 2 ∧ beta ℂ (bracket p) = 2 ∧ alphaA ℂ (P426 p) = 2 ∧
      betaA ℂ (P426 p) = 2 ∧ alphaL ℂ (bracket p) = 3 ∧ betaL ℂ (bracket p) = 3 := by
  refine invariants_skew012_222233 (mul_zero_one p) (mul_kill01 p) fun (x : P426 p) hx ↦ ?_
  have h2 := congrArg (fun v : P426 p ↦ v.val 2) hx
  have h3 := congrArg (fun v : P426 p ↦ v.val 3) hx
  rw [CommAssocSpace.mul_val, CommAssocSpace.zero_val] at h2 h3
  simp only [Pi.zero_apply, mul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, diagDyad_apply, symDyad_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, mul_zero, zero_add, add_zero] at h2 h3
  have hx01 : x.val 0 = 0 ∨ x.val 1 = 0 := by
    have h2mul : (2 : ℂ) * (x.val 0 * x.val 1) = 0 := by
      calc (2 : ℂ) * (x.val 0 * x.val 1) = x.val 0 * x.val 1 + x.val 1 * x.val 0 := by ring
        _ = 0 := h3
    exact mul_eq_zero.mp ((mul_eq_zero.mp h2mul).resolve_left (by norm_num))
  rcases hx01 with hx0 | hx1
  · rw [hx0, zero_mul, zero_add] at h2
    exact ⟨hx0, mul_self_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hp)⟩
  · rw [hx1, zero_mul, mul_zero, add_zero] at h2
    exact ⟨mul_self_eq_zero.mp h2, hx1⟩

end P426

end PoissonAlgebra

end Papers.arxiv_2405_05859
