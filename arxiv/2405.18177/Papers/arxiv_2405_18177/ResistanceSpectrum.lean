module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18177.Defs
public import Papers.arxiv_2405_18177.SpectralInertia

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Block
import Papers.arxiv_2405_18177.LaplacianSpectrum
import Papers.arxiv_2405_18177.Preliminaries
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Resistance Spectrum, Graph Operations & Kirchhoff Index Upper Bound

Formalizes the resistance all-ones polynomial (`RJ`), double graph `D₂G`, lexicographic product
`G[K₂]`, and Cauchy–Schwarz Kirchhoff index bound from Section 5 (*Resistance spectrum*,
`resreg.tex:664-733, 798-815`) of Haritha T and Chithra A, "On the resistance regular graphs"
(`arXiv:2405.18177`). Results for `K_n × K₂` live in `CompleteBoxSpectrum`.

## Main declarations

- **All-ones polynomial**: `resAllOnesPoly`, `resAllOnesPoly_def`,
  `aeval_resAllOnesPoly_eq_allOnes`, `exists_poly_aeval_resMatrix_eq_allOnes`.
- **Double graph `D₂G`**: `resSpectrum_doubleGraph`, `resEnergy_doubleGraph`,
  `isResRegularOf_doubleGraph`.
- **Lexicographic product `G[K₂]`**: `resSpectrum_lexProd_top`, `resEnergy_lexProd_top`,
  `isResRegularOf_lexProd_top`.
- **Kirchhoff index upper bound**: `kirchhoffIndex_le_half_sqrt_card_mul_resSqSum`.

## Source correspondence

- `resreg.tex:666-668` (`\label{RJ}`): `resAllOnesPoly`, `aeval_resAllOnesPoly_eq_allOnes`,
  `exists_poly_aeval_resMatrix_eq_allOnes`.
- `resreg.tex:674-700`: `resSpectrum_doubleGraph`, `resEnergy_doubleGraph`,
  `isResRegularOf_doubleGraph`.
- `resreg.tex:708-733`: `resSpectrum_lexProd_top`, `resEnergy_lexProd_top`,
  `isResRegularOf_lexProd_top`.
- `resreg.tex:798-815`: `kirchhoffIndex_le_half_sqrt_card_mul_resSqSum`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped InnerProductSpace Matrix Polynomial

section AllOnesPoly

/-- Explicit polynomial `Q(x)` sending the resistance matrix `resMatrix G` of a connected
`k`-resistance regular graph `G` to the all-ones matrix `allOnesMatrix V`. -/
noncomputable def resAllOnesPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℝ) : ℝ[X] :=
  lagrangeAllOnesPoly (resMatrix G) k

theorem resAllOnesPoly_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℝ) :
    resAllOnesPoly G k = lagrangeAllOnesPoly (resMatrix G) k := by
  rfl

/-- **Proposition `RJ` (`resreg.tex:666-668`, explicit polynomial)**: if `G` is connected and
`k`-resistance regular, then `resAllOnesPoly G k` evaluates at `resMatrix G` to `allOnesMatrix V`.
-/
theorem aeval_resAllOnesPoly_eq_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℝ} (hk : IsResRegularOf G k) :
    Polynomial.aeval (resMatrix G) (resAllOnesPoly G k) = allOnesMatrix V := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hR0 : resMatrix G = 0 := by
      ext i j; rw [Subsingleton.elim i j]; simp
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let _ : Unique V := ⟨⟨v₀⟩, fun x ↦ Subsingleton.elim x v₀⟩
    have hk0 : k = 0 := by
      have h := (isResRegularOf_iff G k).mp hk v₀
      rw [resDegree_def] at h
      simp only [Fintype.sum_unique] at h
      rw [Subsingleton.elim default v₀, resDist_self] at h
      exact h.symm
    have hcard : Fintype.card V = 1 := Fintype.card_unique
    have hJ1 : allOnesMatrix V = 1 := by
      ext i j; rw [Subsingleton.elim i j]; simp [allOnesMatrix_apply]
    have hroots : ((0 : Matrix V V ℝ).charpoly).roots = {0} := by
      rw [Matrix.charpoly_zero, hcard, pow_one, Polynomial.roots_X]
    rw [resAllOnesPoly_def, lagrangeAllOnesPoly_def, hR0, hk0]
    simp only [hroots, Multiset.toFinset_singleton, Finset.erase_singleton, Finset.prod_empty,
      Polynomial.eval_one, hcard, Nat.cast_one, div_one, map_one, mul_one, hJ1]
  · rw [resAllOnesPoly_def]
    refine aeval_lagrangeAllOnesPoly_eq_allOnes (isSymm_resMatrix G) (isIrreducible_resMatrix hG)
      fun i ↦ ?_
    simpa [resDegree_def, resMatrix_apply] using (isResRegularOf_iff G k).mp hk i

/-- **Proposition `RJ` (`resreg.tex:666-668`, existence)**: if `G` is connected and resistance
regular, then `allOnesMatrix V` is a polynomial in `resMatrix G`. -/
theorem exists_poly_aeval_resMatrix_eq_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hk : IsResRegular G) :
    ∃ Q : ℝ[X], Polynomial.aeval (resMatrix G) Q = allOnesMatrix V := by
  rcases (isResRegular_def G).mp hk with ⟨k, hk⟩
  exact ⟨resAllOnesPoly G k, aeval_resAllOnesPoly_eq_allOnes hG hk⟩

end AllOnesPoly

section BlockEigenHelpers

private def sumEquivProdBool (V : Type*) : V ⊕ V ≃ V × Bool where
  toFun := Sum.elim (fun u ↦ (u, false)) (fun u ↦ (u, true))
  invFun p := if p.2 then Sum.inr p.1 else Sum.inl p.1
  left_inv x := by cases x <;> rfl
  right_inv p := by rcases p with ⟨u, b⟩; cases b <;> rfl

private lemma resMatrix_twoCopy_reindex {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph (V × Bool)} {d : ℝ}
    (hres : ∀ x y : V × Bool, resDist H x y =
      if x = y then 0 else if x.1 = y.1 then d⁻¹ else resDist G x.1 y.1 / 4 + (2 * d)⁻¹) :
    let B₀ := (1 / 4 : ℝ) • resMatrix G + (2 * d)⁻¹ • (allOnesMatrix V - 1)
    let B₁ := (1 / 4 : ℝ) • resMatrix G + (2 * d)⁻¹ • (allOnesMatrix V + 1)
    (resMatrix H).reindex (sumEquivProdBool V).symm (sumEquivProdBool V).symm =
      Matrix.fromBlocks B₀ B₁ B₁ B₀ := by
  intro B₀ B₁
  ext (u | u) (v | v) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      sumEquivProdBool, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, resMatrix_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, hres, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_false, and_true, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul, B₀, B₁] <;>
    by_cases huv : u = v <;> simp [huv, resDist_self] <;> ring

private lemma resSpectrum_twoCopy {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph (V × Bool)} (hG : G.Connected) {k d : ℝ}
    (hk : IsResRegularOf G k)
    (hres : ∀ x y : V × Bool, resDist H x y =
      if x = y then 0 else if x.1 = y.1 then d⁻¹ else resDist G x.1 y.1 / 4 + (2 * d)⁻¹) :
    resSpectrum H =
      ((resEigenvalues G ⟨0, Fintype.card_pos⟩ / 2 + (Fintype.card V : ℝ) / d) ::ₘ
        (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map fun i ↦ resEigenvalues G i / 2) +
        Multiset.replicate (Fintype.card V) (-(1 : ℝ) / d) := by
  set n := Fintype.card V
  let k0 : Fin n := ⟨0, Fintype.card_pos⟩
  let B₀ := (1 / 4 : ℝ) • resMatrix G + (2 * d)⁻¹ • (allOnesMatrix V - 1)
  let B₁ := (1 / 4 : ℝ) • resMatrix G + (2 * d)⁻¹ • (allOnesMatrix V + 1)
  have hblk := resMatrix_twoCopy_reindex hres
  have hcp : (resMatrix H).charpoly = (Matrix.fromBlocks B₀ B₁ B₁ B₀).charpoly := by
    rw [← hblk, Matrix.charpoly_reindex]
  rw [resSpectrum_eq_roots, hcp, roots_charpoly_fromBlocks_symm_block]
  have hsub : B₀ - B₁ = (-(1 : ℝ) / d) • (1 : Matrix V V ℝ) + (0 : ℝ) • allOnesMatrix V := by
    ext i j
    simp only [B₀, B₁, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      allOnesMatrix_apply, smul_eq_mul, zero_mul, add_zero]
    ring
  have hroots_sub : (B₀ - B₁).charpoly.roots = Multiset.replicate n (-(1 : ℝ) / d) := by
    rw [hsub, roots_charpoly_smul_one_add_smul_allOnes, mul_zero, add_zero,
      ← Multiset.replicate_succ, Nat.sub_add_cancel Fintype.card_pos]
  have hadd : B₀ + B₁ = (1 / 2 : ℝ) • resMatrix G + (1 / d) • allOnesMatrix V := by
    ext i j
    simp only [B₀, B₁, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      allOnesMatrix_apply, smul_eq_mul]
    ring
  have hroots_add : (B₀ + B₁).charpoly.roots =
      ((resEigenvalues G k0 / 2 + (n : ℝ) / d) ::ₘ
        (Finset.univ.erase k0).val.map fun i ↦ resEigenvalues G i / 2) := by
    rcases subsingleton_or_nontrivial V with hsubV | hnontriv
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      let _ : Unique V := ⟨⟨v₀⟩, fun x ↦ Subsingleton.elim x v₀⟩
      have hcard : Fintype.card V = 1 := Fintype.card_unique
      have hR0 : resMatrix G = 0 := by ext i j; rw [Subsingleton.elim i j]; simp
      have hJ1 : allOnesMatrix V = 1 := by
        ext i j; rw [Subsingleton.elim i j]; simp [allOnesMatrix_apply]
      have hadd1 : B₀ + B₁ = (1 / d : ℝ) • (1 : Matrix V V ℝ) + (0 : ℝ) • allOnesMatrix V := by
        rw [hadd, hR0, hJ1, smul_zero, zero_add, zero_smul, add_zero]
      have heig0 : resEigenvalues G k0 = 0 := by
        have hs := sum_resEigenvalues_eq_zero G
        have hu : (Finset.univ : Finset (Fin n)) = {k0} := by
          ext x; simp [Fin.ext_iff, show x.val = 0 by omega, k0]
        simpa [hu] using hs
      have her : (Finset.univ.erase k0).val = 0 := by
        rw [← Finset.empty_val, congrArg Finset.val (show Finset.univ.erase k0 = ∅ by
          ext x; simp [Fin.ext_iff, show x.val = 0 by omega, k0])]
      rw [hadd1, roots_charpoly_smul_one_add_smul_allOnes, her, Multiset.map_zero, heig0,
        show (Fintype.card V : ℝ) = 1 by exact_mod_cast hcard,
        show Fintype.card V - 1 = 0 by omega]
      simp
    · let eFin : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
      let hH := isHermitian_resMatrix G
      let B := hH.eigenvectorBasis.reindex eFin.symm
      have hB_eq : ∀ i : Fin n, B i = hH.eigenvectorBasis (eFin i) := fun i ↦ by
        simp [B, OrthonormalBasis.reindex_apply]
      have hB_eig : ∀ i : Fin n, resMatrix G *ᵥ ⇑(B i) = resEigenvalues G i • ⇑(B i) := by
        intro i
        have h1 : hH.eigenvalues (eFin i) = resEigenvalues G i := by
          rw [resMatrix_eigenvalues_eq G (eFin i), Equiv.symm_apply_apply]
        rw [hB_eq i, ← h1]
        exact hH.mulVec_eigenvectorBasis (eFin i)
      have hirr := isIrreducible_resMatrix hG
      have hk_eq : resEigenvalues G k0 = k := by
        rw [← resSpectralRadius_eq_resEigenvalues_zero, hk.resSpectralRadius_eq]
      have hR_ones : resMatrix G *ᵥ (fun _ : V ↦ (1 : ℝ)) = k • (fun _ : V ↦ (1 : ℝ)) :=
        (isResRegularOf_iff_mulVec_one G k).mp hk
      obtain ⟨α, hα⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ one_pos) hR_ones
        (hk_eq ▸ hB_eig k0)
      have hα_ne : α ≠ 0 := by
        intro h0
        have hnorm := B.orthonormal.1 k0
        have hBz : B k0 = 0 := PiLp.ext fun i ↦ by simpa [h0] using congrFun hα i
        rw [hBz, norm_zero] at hnorm
        exact zero_ne_one hnorm
      let μ : Fin n → ℝ := fun i ↦
        if i = k0 then resEigenvalues G k0 / 2 + (n : ℝ) / d else resEigenvalues G i / 2
      have hM_eig : ∀ i : Fin n, (B₀ + B₁) *ᵥ ⇑(B i) = μ i • ⇑(B i) := by
        intro i
        rw [hadd, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hB_eig i]
        by_cases hi : i = k0
        · subst hi
          have hJ : allOnesMatrix V *ᵥ ⇑(B k0) = (n : ℝ) • ⇑(B k0) := by
            ext v
            simp only [Matrix.mulVec, dotProduct, allOnesMatrix_apply, one_mul, Pi.smul_apply,
              smul_eq_mul, congrFun hα, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
          rw [hJ, smul_smul, smul_smul, ← add_smul]
          congr 1; simp [μ]; ring
        · have horth : ⟪B i, B k0⟫_ℝ = 0 := B.orthonormal.2 hi
          have hsum : ∑ v : V, B i v = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
            have hdot : (∑ v : V, B i v) * α = 0 := by
              simpa [dotProduct, congrFun hα, ← Finset.sum_mul] using horth
            exact (mul_eq_zero.mp hdot).resolve_right hα_ne
          have hJ : allOnesMatrix V *ᵥ ⇑(B i) = 0 := by
            ext v; simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply, hsum]
          rw [hJ, smul_zero, add_zero, smul_smul]
          congr 1; simp [μ, hi]; ring
      have hcpM := charpoly_eq_prod_of_orthonormalBasis eFin B μ hM_eig
      rw [hcpM, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
        Polynomial.X_sub_C_ne_zero (μ k))]
      simp only [Polynomial.roots_X_sub_C]
      have hbind : (Finset.univ.val.bind fun k ↦ ({μ k} : Multiset ℝ)) = Finset.univ.val.map μ :=
        Multiset.induction_on Finset.univ.val (by simp) fun _ _ _ ↦ by simp
      rw [hbind]
      have hsplit : (Finset.univ : Finset (Fin n)).val = k0 ::ₘ (Finset.univ.erase k0).val := by
        rw [← Finset.insert_val_of_notMem (Finset.notMem_erase k0 _),
          Finset.insert_erase (Finset.mem_univ k0)]
      rw [hsplit, Multiset.map_cons, show μ k0 = resEigenvalues G k0 / 2 + (n : ℝ) / d by simp [μ]]
      congr 1
      refine Multiset.map_congr rfl fun i hi ↦ ?_
      have hne : i ≠ k0 := (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1
      simp [μ, hne]
  rw [hroots_add, hroots_sub]

private lemma resEnergy_twoCopy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph (V × Bool)} (hG : G.Connected) {k d : ℝ}
    (hk : IsResRegularOf G k) (hd : 0 < d)
    (hres : ∀ x y : V × Bool, resDist H x y =
      if x = y then 0 else if x.1 = y.1 then d⁻¹ else resDist G x.1 y.1 / 4 + (2 * d)⁻¹) :
    resEnergy H = resSpectralRadius G + 2 * (Fintype.card V : ℝ) / d := by
  have : Nonempty V := hG.nonempty
  set n := Fintype.card V
  let k0 : Fin n := ⟨0, Fintype.card_pos⟩
  rw [resEnergy_eq_sum_resSpectrum_abs, resSpectrum_twoCopy hG hk hres,
    Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, Multiset.map_map]
  have hlead_nonneg : 0 ≤ resEigenvalues G k0 / 2 + (n : ℝ) / d := by
    rw [← resSpectralRadius_eq_resEigenvalues_zero G]
    exact add_nonneg (div_nonneg (resSpectralRadius_nonneg G) (by norm_num))
      (div_nonneg (Nat.cast_nonneg n) hd.le)
  have htail_eq : (Finset.univ.erase k0).val.map (abs ∘ fun i ↦ resEigenvalues G i / 2) =
      (Finset.univ.erase k0).val.map fun i ↦ -(resEigenvalues G i / 2) := by
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    have hne : i ≠ k0 := (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1
    have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
      have := i.isLt; have := k0.isLt; by_contra hle; simp only [not_lt] at hle
      exact hne (Fin.ext (by omega)))
    have hneg : resEigenvalues G i / 2 < 0 :=
      div_neg_of_neg_of_pos (resEigenvalues_neg_of_ne_zero hG hne) (by norm_num)
    exact abs_of_neg hneg
  have hsum_tail :
      ((Finset.univ.erase k0).val.map fun i ↦ -(resEigenvalues G i / 2)).sum =
        resEigenvalues G k0 / 2 := by
    change ∑ i ∈ Finset.univ.erase k0, -(resEigenvalues G i / 2) = resEigenvalues G k0 / 2
    have hs := sum_resEigenvalues_eq_zero G
    rw [← Finset.add_sum_erase Finset.univ (resEigenvalues G) (Finset.mem_univ k0)] at hs
    have hsum_er : ∑ i ∈ Finset.univ.erase k0, resEigenvalues G i = -resEigenvalues G k0 := by
      linarith
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, hsum_er]
    ring
  rw [abs_of_nonneg hlead_nonneg, htail_eq, hsum_tail,
    abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hd), neg_div, neg_neg,
    ← resSpectralRadius_eq_resEigenvalues_zero G]
  ring

private lemma isResRegularOf_twoCopy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph (V × Bool)} (hG : G.Connected) {k d : ℝ}
    (hk : IsResRegularOf G k)
    (hres : ∀ x y : V × Bool, resDist H x y =
      if x = y then 0 else if x.1 = y.1 then d⁻¹ else resDist G x.1 y.1 / 4 + (2 * d)⁻¹) :
    IsResRegularOf H (k / 2 + (Fintype.card V : ℝ) / d) := by
  have : Nonempty V := hG.nonempty
  rw [isResRegularOf_iff]
  rintro ⟨u, b⟩
  rw [resDegree_def, Fintype.sum_prod_type]
  have hpair : ∀ v : V,
      (∑ c : Bool, resDist H (u, b) (v, c)) = resDist G u v / 2 + d⁻¹ := fun v ↦ by
    have hsum : (∑ c : Bool, resDist H (u, b) (v, c)) =
        resDist H (u, b) (v, b) + resDist H (u, b) (v, !b) := by
      cases b <;> simp [add_comm]
    rw [hsum, hres (u, b) (v, b), hres (u, b) (v, !b)]
    by_cases huv : u = v
    · subst huv
      cases b <;> simp [resDist_self]
    · have hne1 : (u, b) ≠ (v, b) := fun h ↦ huv (congrArg Prod.fst h)
      have hne2 : (u, b) ≠ (v, !b) := fun h ↦ huv (congrArg Prod.fst h)
      simp only [hne1, hne2, huv, ↓reduceIte]
      ring
  simp_rw [hpair, Finset.sum_add_distrib, ← Finset.sum_div, ← resDegree_def,
    (isResRegularOf_iff G k).mp hk u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 0 < G.degree u := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hG.preconnected u v
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ z _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (G.mem_neighborFinset u z).mpr hadj⟩

end BlockEigenHelpers

section DoubleGraphSpectrum

/-- **Resistance spectrum of the double graph `D₂G` (`resreg.tex:674-680`)**:
for an `r`-regular, `k`-resistance regular connected graph `G` on `n ≥ 2` vertices,
`Spec_R(D₂G)` consists of `ρ₁/2 + n/r`, `ρᵢ/2` (`i ≥ 2`), and `-1/r` with multiplicity `n`. -/
theorem resSpectrum_doubleGraph {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {k : ℝ} (hk : IsResRegularOf G k) :
    resSpectrum (doubleGraph G) =
      ((resEigenvalues G ⟨0, Fintype.card_pos⟩ / 2 + (Fintype.card V : ℝ) / (r : ℝ)) ::ₘ
        (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map fun i ↦ resEigenvalues G i / 2) +
        Multiset.replicate (Fintype.card V) (-(1 : ℝ) / (r : ℝ)) := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast hreg v₀ ▸ degree_pos_of_connected hG v₀
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  refine resSpectrum_twoCopy hG hk fun x y ↦ ?_
  rw [resDist_doubleGraph hG x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hfst : x.1 = y.1
    · simp [hxy, hfst, hreg x.1]
    · simp only [hxy, hfst, ↓reduceIte, hreg x.1, hreg y.1]
      field_simp [hr_ne]; ring

/-- **Resistance energy of `D₂G` (`resreg.tex:694-697`)**:
`E_R(D₂G) = ρ₁(G) + 2n / r`. -/
theorem resEnergy_doubleGraph {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {k : ℝ} (hk : IsResRegularOf G k) :
    resEnergy (doubleGraph G) = resSpectralRadius G + 2 * (Fintype.card V : ℝ) / (r : ℝ) := by
  obtain ⟨v₀⟩ := hG.nonempty
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast hreg v₀ ▸ degree_pos_of_connected hG v₀
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  refine resEnergy_twoCopy hG hk hr_pos fun x y ↦ ?_
  rw [resDist_doubleGraph hG x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hfst : x.1 = y.1
    · simp [hxy, hfst, hreg x.1]
    · simp only [hxy, hfst, ↓reduceIte, hreg x.1, hreg y.1]
      field_simp [hr_ne]; ring

/-- **Resistance regularity of `D₂G` (`resreg.tex:698-700`)**:
`D₂G` is `(k / 2 + n / r)`-resistance regular. -/
theorem isResRegularOf_doubleGraph {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {k : ℝ} (hk : IsResRegularOf G k) :
    IsResRegularOf (doubleGraph G) (k / 2 + (Fintype.card V : ℝ) / (r : ℝ)) := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  have hr_pos : (0 : ℝ) < r := by
    exact_mod_cast hreg v₀ ▸ degree_pos_of_connected hG v₀
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  refine isResRegularOf_twoCopy hG hk fun x y ↦ ?_
  rw [resDist_doubleGraph hG x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hfst : x.1 = y.1
    · simp [hxy, hfst, hreg x.1]
    · simp only [hxy, hfst, ↓reduceIte, hreg x.1, hreg y.1]
      field_simp [hr_ne]; ring

end DoubleGraphSpectrum

section LexProdTopSpectrum

/-- **Resistance spectrum of `G[K₂]` (`resreg.tex:708-714`)**:
for an `r`-regular, `k`-resistance regular connected graph `G` of order `n ≥ 1`, `Spec_R(G[K₂])`
consists of `ρ₁/2 + n/(r+1)`, `ρᵢ/2` (`i ≥ 2`), and `-1/(r+1)` with multiplicity `n`. -/
theorem resSpectrum_lexProd_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {k : ℝ} (hk : IsResRegularOf G k) :
    resSpectrum (G.lexProd (⊤ : SimpleGraph Bool)) =
      ((resEigenvalues G ⟨0, Fintype.card_pos⟩ / 2 +
          (Fintype.card V : ℝ) / ((r : ℝ) + 1)) ::ₘ
        (Finset.univ.erase ⟨0, Fintype.card_pos⟩).val.map fun i ↦ resEigenvalues G i / 2) +
        Multiset.replicate (Fintype.card V) (-(1 : ℝ) / ((r : ℝ) + 1)) := by
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  refine resSpectrum_twoCopy hG hk fun x y ↦ ?_
  rw [resDist_lexProd_top hG x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hfst : x.1 = y.1
    · simp [hxy, hfst, hreg x.1]
    · simp only [hxy, hfst, ↓reduceIte, hreg x.1, hreg y.1]
      field_simp [hr1_ne]; ring

/-- **Resistance energy of `G[K₂]` (`resreg.tex:727-730`)**:
`E_R(G[K₂]) = ρ₁(G) + 2n / (r + 1)`. -/
theorem resEnergy_lexProd_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {k : ℝ} (hk : IsResRegularOf G k) :
    resEnergy (G.lexProd (⊤ : SimpleGraph Bool)) =
      resSpectralRadius G + 2 * (Fintype.card V : ℝ) / ((r : ℝ) + 1) := by
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  refine resEnergy_twoCopy hG hk (by positivity) fun x y ↦ ?_
  rw [resDist_lexProd_top hG x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hfst : x.1 = y.1
    · simp [hxy, hfst, hreg x.1]
    · simp only [hxy, hfst, ↓reduceIte, hreg x.1, hreg y.1]
      field_simp [hr1_ne]; ring

/-- **Resistance regularity of `G[K₂]` (`resreg.tex:731-733`)**:
`G[K₂]` is `(k / 2 + n / (r + 1))`-resistance regular. -/
theorem isResRegularOf_lexProd_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {k : ℝ} (hk : IsResRegularOf G k) :
    IsResRegularOf (G.lexProd (⊤ : SimpleGraph Bool))
      (k / 2 + (Fintype.card V : ℝ) / ((r : ℝ) + 1)) := by
  classical
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  refine isResRegularOf_twoCopy hG hk fun x y ↦ ?_
  rw [resDist_lexProd_top hG x y]
  by_cases hxy : x = y
  · simp [hxy]
  · by_cases hfst : x.1 = y.1
    · simp [hxy, hfst, hreg x.1]
    · simp only [hxy, hfst, ↓reduceIte, hreg x.1, hreg y.1]
      field_simp [hr1_ne]; ring

end LexProdTopSpectrum

section KirchhoffBound

/-- **Kirchhoff index upper bound (`resreg.tex:798-815`)**: for any finite simple graph `G` on `n`
vertices, `Kf(G) ≤ √(n(n - 1) ∑ ρᵢ(G)²) / 2`. -/
theorem kirchhoffIndex_le_half_sqrt_card_mul_resSqSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    kirchhoffIndex G ≤
      Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * resSqSum G) / 2 := by
  let S : Finset (V × V) := Finset.univ.offDiag
  have hS_sum : ∑ p ∈ S, resDist G p.1 p.2 = 2 * kirchhoffIndex G := by
    rw [kirchhoffIndex_def, ← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      ← Fintype.sum_prod_type (fun p : V × V ↦ resDist G p.1 p.2)]
    refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ ?_
    have heq : p.1 = p.2 := by
      simpa [S, Finset.mem_offDiag, not_not] using hp
    rw [heq, resDist_self]
  have hS_sq : ∑ p ∈ S, (resDist G p.1 p.2) ^ 2 = resSqSum G := by
    rw [resSqSum_eq_sum_sq_resDist,
      ← Fintype.sum_prod_type (fun p : V × V ↦ (resDist G p.1 p.2) ^ 2)]
    refine Finset.sum_subset (Finset.subset_univ S) fun p _ hp ↦ ?_
    have heq : p.1 = p.2 := by
      simpa [S, Finset.mem_offDiag, not_not] using hp
    rw [heq, resDist_self, sq, zero_mul]
  have hS_card : (S.card : ℝ) = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ]
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
    · simp [h0]
    · have hle : Fintype.card V ≤ Fintype.card V * Fintype.card V :=
        Nat.le_mul_self (Fintype.card V)
      rw [Nat.cast_sub hle, Nat.cast_mul]
      ring
  have hcs : (2 * kirchhoffIndex G) ^ 2 ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * resSqSum G := by
    rw [← hS_sum, ← hS_sq, ← hS_card]
    exact _root_.sq_sum_le_card_mul_sum_sq
  have hsqrt := Real.le_sqrt_of_sq_le hcs
  linarith

end KirchhoffBound

end Papers.arxiv_2405_18177
