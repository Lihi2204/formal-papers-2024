module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Spherically
   orderable groups", arXiv:2407.13600, https://arxiv.org/abs/2407.13600. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2407_13600.Defs

/-!
# Groups with Empty Spherical Spectrum (`Theorem \label{th_sp_empty}` and `Remark \label{rem_tf}`)

This module formalizes `Theorem \label{th_sp_empty}` (`main.tex:330–344`) and
`Remark \label{rem_tf}` (`main.tex:517–521`) of `arXiv:2407.13600`:
- **Torsion-Free Non-Abelian Semidirect Witness (`TorsionFreeEmptySpectrumGroup`)**: the semidirect
  product `(ℕ → ℤ) ⋊_τ ℤ` where `τ` swaps coordinates `0 ↔ 1` and fixes `k ≥ 2` is a torsion-free
  non-abelian group with empty spherical spectrum (`sphericalSpectrum = ∅`), proving that
  commutativity is essential in `Theorem \label{th_tf_tot}` (`Remark \label{rem_tf}`).
- **Sudoplatov's Exact Group Presentation (`SudoplatovPresentedGroup`)**: the `PresentedGroup` on
  generators $\{a_n \mid n \ge 1\} \cup \{b, c\}$ with defining relations $b a_1 c = a_2$,
  $b a_2 c = a_1$, and $b a_n c = a_n$ ($n \ge 3$) admits a canonical homomorphism into
  `TorsionFreeEmptySpectrumGroup` separating all $\{a_n \mid n \ge 1\}$, and therefore satisfies
  `sphericalSpectrum SudoplatovPresentedGroup = ∅` (`Theorem \label{th_sp_empty}`).

## Main declarations

- `Papers.arxiv_2407_13600.TorsionFreeEmptySpectrumGroup`,
  `Papers.arxiv_2407_13600.isMulTorsionFree_torsionFreeEmptySpectrumGroup`,
  `Papers.arxiv_2407_13600.not_comm_torsionFreeEmptySpectrumGroup`,
  `Papers.arxiv_2407_13600.isNotSphericallyOrderable_torsionFreeEmptySpectrumGroup`.
- `Papers.arxiv_2407_13600.SudoplatovGen`,
  `Papers.arxiv_2407_13600.sudoplatovRels`,
  `Papers.arxiv_2407_13600.SudoplatovPresentedGroup`,
  `Papers.arxiv_2407_13600.sudoplatovToSemidirect`,
  `Papers.arxiv_2407_13600.isNotSphericallyOrderable_sudoplatovPresentedGroup`.
- `Papers.arxiv_2407_13600.exists_sphericalSpectrum_eq_empty`,
  `Papers.arxiv_2407_13600.exists_torsionFree_noncomm_sphericalSpectrum_eq_empty`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.13600`, Section 2,
lines 326–345 and 517–522).
-/

@[expose] public section

namespace Papers.arxiv_2407_13600

/-- Automorphism of `Multiplicative (ℕ → ℤ)` swapping coordinates `0 ↔ 1` and fixing `k ≥ 2`. -/
def swapFirstTwoMulAut : MulAut (Multiplicative (ℕ → ℤ)) where
  toFun v := Multiplicative.ofAdd (Multiplicative.toAdd v ∘ Equiv.swap 0 1)
  invFun v := Multiplicative.ofAdd (Multiplicative.toAdd v ∘ Equiv.swap 0 1)
  left_inv v := by
    apply Multiplicative.toAdd.injective
    ext k
    simp [Function.comp_apply]
  right_inv v := by
    apply Multiplicative.toAdd.injective
    ext k
    simp [Function.comp_apply]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    ext k
    simp [Function.comp_apply]

/-- Action homomorphism `Multiplicative ℤ →* MulAut (Multiplicative (ℕ → ℤ))` sending `k` to
`swapFirstTwoMulAut ^ k`. -/
def swapFirstTwoAction : Multiplicative ℤ →* MulAut (Multiplicative (ℕ → ℤ)) where
  toFun k := swapFirstTwoMulAut ^ (Multiplicative.toAdd k)
  map_one' := zpow_zero swapFirstTwoMulAut
  map_mul' x y := zpow_add swapFirstTwoMulAut (Multiplicative.toAdd x) (Multiplicative.toAdd y)

/-- Explicit torsion-free non-abelian semidirect product `(ℕ → ℤ) ⋊_τ ℤ` realizing empty spherical
spectrum (`Theorem \label{th_sp_empty}` and `Remark \label{rem_tf}`). -/
abbrev TorsionFreeEmptySpectrumGroup : Type :=
  Multiplicative (ℕ → ℤ) ⋊[swapFirstTwoAction] Multiplicative ℤ

private lemma torsionFreeEmptySpectrumGroup_pow_right (g : TorsionFreeEmptySpectrumGroup) (m : ℕ) :
    (g ^ m).right = g.right ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, SemidirectProduct.mul_right, ih, pow_succ]

private lemma torsionFreeEmptySpectrumGroup_pow_left_of_right_one
    (v : Multiplicative (ℕ → ℤ)) (m : ℕ) :
    ((⟨v, 1⟩ : TorsionFreeEmptySpectrumGroup) ^ m).left = v ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ, SemidirectProduct.mul_left, ih]
    have h1 : (⟨v, (1 : Multiplicative ℤ)⟩ : TorsionFreeEmptySpectrumGroup) ^ m = ⟨v ^ m, 1⟩ := by
      refine SemidirectProduct.ext ih ?_
      rw [torsionFreeEmptySpectrumGroup_pow_right, one_pow]
    rw [h1]
    simp [pow_succ]

/-- **`Remark \label{rem_tf}` (`main.tex:517–521`, torsion-freeness)**:
`TorsionFreeEmptySpectrumGroup` is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_torsionFreeEmptySpectrumGroup :
    IsMulTorsionFree TorsionFreeEmptySpectrumGroup := by
  refine ⟨fun {m} hm a b hab hpow ↦ ?_⟩
  have hcomm_inv : Commute a b⁻¹ := hab.inv_right
  have hmul_pow : (a * b⁻¹) ^ m = 1 := by
    rw [hcomm_inv.mul_pow, inv_pow, hpow, mul_inv_cancel]
  set g := a * b⁻¹
  have hg_right : g.right ^ m = 1 := by
    rw [← torsionFreeEmptySpectrumGroup_pow_right, hmul_pow]
    rfl
  have hr1 : g.right = 1 := by
    apply Multiplicative.toAdd.injective
    have hm_z : (m : ℤ) • Multiplicative.toAdd g.right = 0 := by
      simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hg_right
    have hm_ne : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    exact (smul_eq_zero.mp hm_z).resolve_left hm_ne
  have hg_eq : g = ⟨g.left, 1⟩ := SemidirectProduct.ext rfl hr1
  rw [hg_eq] at hmul_pow
  have hl_pow : g.left ^ m = 1 := by
    rw [← torsionFreeEmptySpectrumGroup_pow_left_of_right_one, hmul_pow]
    rfl
  have hl1 : g.left = 1 := by
    apply Multiplicative.toAdd.injective
    ext k
    have hk : m • (Multiplicative.toAdd g.left k) = 0 := by
      have := congrFun (congrArg Multiplicative.toAdd hl_pow) k
      simpa [← ofAdd_nsmul] using this
    simpa [nsmul_eq_mul, hm] using hk
  have hg1 : a * b⁻¹ = 1 := by
    change g = 1
    rw [hg_eq, hl1]
    rfl
  exact eq_of_mul_inv_eq_one hg1

/-- `TorsionFreeEmptySpectrumGroup` is non-abelian (illustrating `Remark \label{rem_tf}`,
`main.tex:519–521`). -/
theorem not_comm_torsionFreeEmptySpectrumGroup :
    ¬ ∀ x y : TorsionFreeEmptySpectrumGroup, x * y = y * x := by
  intro hcomm
  let e0 : TorsionFreeEmptySpectrumGroup :=
    ⟨Multiplicative.ofAdd (Pi.single 0 (1 : ℤ)), 1⟩
  let t : TorsionFreeEmptySpectrumGroup := ⟨1, Multiplicative.ofAdd (1 : ℤ)⟩
  have heq : (t * e0).left = (e0 * t).left := congrArg SemidirectProduct.left (hcomm t e0)
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left] at heq
  have hval := congrFun (congrArg Multiplicative.toAdd heq) 0
  simp [e0, t, swapFirstTwoAction, swapFirstTwoMulAut] at hval

/-- Basis elements `e_k = (Pi.single k 1, 1)` in `TorsionFreeEmptySpectrumGroup`. -/
def semidirectBasisElem (k : ℕ) : TorsionFreeEmptySpectrumGroup :=
  ⟨Multiplicative.ofAdd (Pi.single k (1 : ℤ)), 1⟩

private lemma semidirectBasisElem_injective : Function.Injective semidirectBasisElem := by
  intro i j hij
  by_contra hne
  have hl := congrFun (congrArg Multiplicative.toAdd (congrArg SemidirectProduct.left hij)) i
  simp [semidirectBasisElem, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hl

private lemma swapFirstTwoAction_ofAdd_one :
    swapFirstTwoAction (Multiplicative.ofAdd (1 : ℤ)) = swapFirstTwoMulAut :=
  zpow_one swapFirstTwoMulAut

private lemma swapFirstTwoMulAut_ofAdd (f : ℕ → ℤ) :
    swapFirstTwoMulAut (Multiplicative.ofAdd f) =
      Multiplicative.ofAdd (f ∘ Equiv.swap 0 1) := rfl

private lemma conj_semidirectBasisElem (k : ℕ) :
    (⟨1, Multiplicative.ofAdd (1 : ℤ)⟩ : TorsionFreeEmptySpectrumGroup) *
      semidirectBasisElem k *
      (⟨1, Multiplicative.ofAdd (1 : ℤ)⟩ : TorsionFreeEmptySpectrumGroup)⁻¹ =
      semidirectBasisElem (Equiv.swap 0 1 k) := by
  refine SemidirectProduct.ext ?_ ?_
  · apply Multiplicative.toAdd.injective
    ext r
    dsimp only [semidirectBasisElem]
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left]
    simp only [one_mul, mul_one, map_one, inv_one, swapFirstTwoAction_ofAdd_one,
      swapFirstTwoMulAut_ofAdd, toAdd_ofAdd, Function.comp_apply]
    by_cases hrk : Equiv.swap 0 1 r = k
    · have hkr : r = Equiv.swap 0 1 k := by rw [← hrk, Equiv.swap_apply_self]
      rw [hrk, hkr, Pi.single_eq_same, Pi.single_eq_same]
    · have hkr : r ≠ Equiv.swap 0 1 k := fun h ↦ hrk (by rw [h, Equiv.swap_apply_self])
      rw [Pi.single_eq_of_ne hrk, Pi.single_eq_of_ne hkr]
  · simp [semidirectBasisElem]

/-- **`Theorem \label{th_sp_empty}` and `Remark \label{rem_tf}` (Semidirect Witness)**:
`TorsionFreeEmptySpectrumGroup` has empty spherical spectrum (`IsNotSphericallyOrderable`). -/
theorem isNotSphericallyOrderable_torsionFreeEmptySpectrumGroup :
    IsNotSphericallyOrderable TorsionFreeEmptySpectrumGroup := by
  rw [isNotSphericallyOrderable_iff]
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hn2, K, hK⟩
  let x : Fin n → TorsionFreeEmptySpectrumGroup := fun i ↦ semidirectBasisElem i.val
  have hx_inj : Function.Injective x := fun i j hij ↦
    Fin.ext (semidirectBasisElem_injective hij)
  let t : TorsionFreeEmptySpectrumGroup := ⟨1, Multiplicative.ofAdd (1 : ℤ)⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hact : (fun i : Fin n ↦ t * x i * t⁻¹) = x ∘ τ := by
    funext i
    simp only [x, Function.comp_apply, t, conj_semidirectBasisElem]
    congr 1
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi0, hi_eq]
      simp [τ]
    · by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi1, hi_eq]
        simp [τ]
      · have hi_ne0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
        have hi_ne1 : i ≠ ⟨1, by omega⟩ := fun h ↦ hi1 (congrArg Fin.val h)
        rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
        simp [τ, Equiv.swap_apply_of_ne_of_ne hi_ne0 hi_ne1]
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  rcases hK.isSphericalOrder.mem_or_swap h01 x with hKx | hKsw
  · have hKconj : K (fun i ↦ t * x i * t⁻¹) :=
      hK.mul_right (fun i ↦ t * x i) t⁻¹ (hK.mul_left x t hKx)
    rw [hact] at hKconj
    exact ((hK.isSphericalOrder.swap_iff_not_injective h01 x).mp ⟨hKx, hKconj⟩) hx_inj
  · have hKconj : K (fun i ↦ t * (x ∘ τ) i * t⁻¹) :=
      hK.mul_right (fun i ↦ t * (x ∘ τ) i) t⁻¹ (hK.mul_left (x ∘ τ) t hKsw)
    have hact2 : (fun i : Fin n ↦ t * (x ∘ τ) i * t⁻¹) = x := by
      funext i
      change t * x (τ i) * t⁻¹ = x i
      have := congrFun hact (τ i)
      dsimp only [Function.comp_apply] at this
      rw [this]
      simp [τ]
    rw [hact2] at hKconj
    exact ((hK.isSphericalOrder.swap_iff_not_injective h01 x).mp ⟨hKconj, hKsw⟩) hx_inj

/-- Generators `{a_{n+1} | n : ℕ} ∪ {b, c}` of Sudoplatov's group presentation in
`Theorem \label{th_sp_empty}` (`main.tex:330–333`, where `SudoplatovGen.a k` represents
$a_{k+1}$ for $k \in \mathbb{N}$). -/
inductive SudoplatovGen : Type
  | a (k : ℕ) : SudoplatovGen
  | b : SudoplatovGen
  | c : SudoplatovGen
  deriving DecidableEq

/-- Defining relators of Sudoplatov's group (`main.tex:331–333`):
$b a_1 c = a_2$, $b a_2 c = a_1$, and $b a_n c = a_n$ for $n \ge 3$ ($k \ge 2$). -/
def sudoplatovRels : Set (FreeGroup SudoplatovGen) :=
  {FreeGroup.of .b * FreeGroup.of (.a 0) * FreeGroup.of .c * (FreeGroup.of (.a 1))⁻¹} ∪
  {FreeGroup.of .b * FreeGroup.of (.a 1) * FreeGroup.of .c * (FreeGroup.of (.a 0))⁻¹} ∪
  (Set.range fun m : ℕ ↦
    FreeGroup.of .b * FreeGroup.of (.a (m + 2)) * FreeGroup.of .c *
      (FreeGroup.of (.a (m + 2)))⁻¹)

/-- Sudoplatov's group `G` from `Theorem \label{th_sp_empty}` (`main.tex:330–344`). -/
abbrev SudoplatovPresentedGroup : Type := PresentedGroup sudoplatovRels

/-- Canonical homomorphism from `SudoplatovPresentedGroup` into `TorsionFreeEmptySpectrumGroup`
sending `a_{k+1} ↦ e_k`, `b ↦ t`, and `c ↦ t⁻¹`. -/
def sudoplatovToSemidirect : SudoplatovPresentedGroup →* TorsionFreeEmptySpectrumGroup :=
  PresentedGroup.toGroup (f := fun g ↦ match g with
    | .a k => semidirectBasisElem k
    | .b => ⟨1, Multiplicative.ofAdd (1 : ℤ)⟩
    | .c => ⟨1, Multiplicative.ofAdd (1 : ℤ)⟩⁻¹) <| by
    intro r hr
    rcases hr with (hr0 | hr1) | ⟨m, rfl⟩
    · rw [Set.mem_singleton_iff] at hr0; subst hr0
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [conj_semidirectBasisElem 0]
      change semidirectBasisElem 1 * (semidirectBasisElem 1)⁻¹ = 1
      exact mul_inv_cancel _
    · rw [Set.mem_singleton_iff] at hr1; subst hr1
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [conj_semidirectBasisElem 1]
      change semidirectBasisElem 0 * (semidirectBasisElem 0)⁻¹ = 1
      exact mul_inv_cancel _
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [conj_semidirectBasisElem (m + 2)]
      have hsw : Equiv.swap 0 1 (m + 2) = m + 2 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [hsw, mul_inv_cancel]

/-- **`Theorem \label{th_sp_empty}` (`main.tex:341–344`, Sudoplatov's Exact Presentation)**:
`SudoplatovPresentedGroup` has empty spherical spectrum (`IsNotSphericallyOrderable`). -/
theorem isNotSphericallyOrderable_sudoplatovPresentedGroup :
    IsNotSphericallyOrderable SudoplatovPresentedGroup := by
  rw [isNotSphericallyOrderable_iff]
  ext n
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hn2, K, hK⟩
  let aGen : ℕ → SudoplatovPresentedGroup := fun k ↦ PresentedGroup.of (.a k)
  let bGen : SudoplatovPresentedGroup := PresentedGroup.of .b
  let cGen : SudoplatovPresentedGroup := PresentedGroup.of .c
  have ha_inj : Function.Injective aGen := fun i j hij ↦ by
    have h := congrArg sudoplatovToSemidirect hij
    simp only [aGen, sudoplatovToSemidirect, PresentedGroup.toGroup.of] at h
    exact semidirectBasisElem_injective h
  have hrel0 : bGen * aGen 0 * cGen = aGen 1 := by
    apply eq_of_mul_inv_eq_one
    change PresentedGroup.mk sudoplatovRels
      (FreeGroup.of .b * FreeGroup.of (.a 0) * FreeGroup.of .c * (FreeGroup.of (.a 1))⁻¹) = 1
    exact (PresentedGroup.mk_eq_one_iff).mpr (Subgroup.subset_normalClosure (Or.inl (Or.inl rfl)))
  have hrel1 : bGen * aGen 1 * cGen = aGen 0 := by
    apply eq_of_mul_inv_eq_one
    change PresentedGroup.mk sudoplatovRels
      (FreeGroup.of .b * FreeGroup.of (.a 1) * FreeGroup.of .c * (FreeGroup.of (.a 0))⁻¹) = 1
    exact (PresentedGroup.mk_eq_one_iff).mpr (Subgroup.subset_normalClosure (Or.inl (Or.inr rfl)))
  have hrel_ge2 : ∀ m : ℕ, bGen * aGen (m + 2) * cGen = aGen (m + 2) := fun m ↦ by
    apply eq_of_mul_inv_eq_one
    change PresentedGroup.mk sudoplatovRels
      (FreeGroup.of .b * FreeGroup.of (.a (m + 2)) * FreeGroup.of .c *
        (FreeGroup.of (.a (m + 2)))⁻¹) = 1
    exact (PresentedGroup.mk_eq_one_iff).mpr (Subgroup.subset_normalClosure (Or.inr ⟨m, rfl⟩))
  let x : Fin n → SudoplatovPresentedGroup := fun i ↦ aGen i.val
  have hx_inj : Function.Injective x := fun i j hij ↦ Fin.ext (ha_inj hij)
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hact_x : (fun i : Fin n ↦ bGen * x i * cGen) = x ∘ τ := by
    funext i
    simp only [x, Function.comp_apply]
    rcases i with ⟨k, hk⟩
    rcases k with _ | _ | m
    · simp [τ, hrel0]
    · simp [τ, hrel1]
    · have hne0 : (⟨m + 2, hk⟩ : Fin n) ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne1 : (⟨m + 2, hk⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [τ, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hrel_ge2 m]
  have hact_sw : (fun i : Fin n ↦ bGen * (x ∘ τ) i * cGen) = x := by
    funext i
    change bGen * x (τ i) * cGen = x i
    have := congrFun hact_x (τ i)
    dsimp only [Function.comp_apply] at this
    rw [this]
    simp [τ]
  have h01 : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  rcases hK.isSphericalOrder.mem_or_swap h01 x with hKx | hKsw
  · have hKbc : K (fun i ↦ bGen * x i * cGen) :=
      hK.mul_right (fun i ↦ bGen * x i) cGen (hK.mul_left x bGen hKx)
    rw [hact_x] at hKbc
    exact ((hK.isSphericalOrder.swap_iff_not_injective h01 x).mp ⟨hKx, hKbc⟩) hx_inj
  · have hKbc : K (fun i ↦ bGen * (x ∘ τ) i * cGen) :=
      hK.mul_right (fun i ↦ bGen * (x ∘ τ) i) cGen (hK.mul_left (x ∘ τ) bGen hKsw)
    rw [hact_sw] at hKbc
    exact ((hK.isSphericalOrder.swap_iff_not_injective h01 x).mp ⟨hKbc, hKsw⟩) hx_inj

/-- **`Theorem \label{th_sp_empty}` (`main.tex:341–344`)**:
there exists a group `G` such that `sphericalSpectrum G = ∅`. -/
theorem exists_sphericalSpectrum_eq_empty :
    ∃ (G : Type) (_ : Group G), sphericalSpectrum G = ∅ :=
  ⟨SudoplatovPresentedGroup, inferInstance, isNotSphericallyOrderable_sudoplatovPresentedGroup⟩

/-- **`Remark \label{rem_tf}` (`main.tex:517–521`)**:
there exists a torsion-free non-abelian group `G` whose spherical spectrum is empty (demonstrating
that commutativity is essential in `Theorem \label{th_tf_tot}`). -/
theorem exists_torsionFree_noncomm_sphericalSpectrum_eq_empty :
    ∃ (G : Type) (_ : Group G),
      IsMulTorsionFree G ∧ ¬ (∀ x y : G, x * y = y * x) ∧ sphericalSpectrum G = ∅ :=
  ⟨TorsionFreeEmptySpectrumGroup, inferInstance,
    isMulTorsionFree_torsionFreeEmptySpectrumGroup,
    not_comm_torsionFreeEmptySpectrumGroup,
    isNotSphericallyOrderable_torsionFreeEmptySpectrumGroup⟩

end Papers.arxiv_2407_13600
