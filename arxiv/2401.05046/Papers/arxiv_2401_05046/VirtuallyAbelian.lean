module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Dekimpe, Maarten Lathouwers, "The
   twisted conjugacy growth of virtually abelian groups", arXiv:2401.05046,
   https://arxiv.org/abs/2401.05046, DOI: https://doi.org/10.1016/j.jalgebra.2025.03.025.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05046.VirtuallyAbelianCosets

import TauCeti.GroupTheory.Finiteness
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Twisted Conjugacy Growth Formula for Virtually Abelian Groups (Theorem 3.7)

Formalization of Theorem 3.7 of
Dekimpe and Lathouwers, *The twisted conjugacy growth of virtually abelian groups*
(`arXiv:2401.05046`), under standard Lean axioms.

## Main declarations

- `layerTwistedConjSet`, `layerTwistedConjCard`, `layerTwistedConjCard_nonneg`:
  the coset layers $F_G^a(r) = \{[g]_\varphi \mid g \in B_G^S(r),\, g a^{-1} \in N\}$.
- `layer_twistedConjGrowth_bigTheta`:
  $\#F_G^a(r) = \Theta(r^{\mathrm{rank}(N) - \mathrm{rank}(\mathrm{Id}_N -
    \tau_a \circ \varphi|_N)})$.
- `twistedConjGrowthFn_virtuallyAbelian_bigTheta`:
  $f_R^S(r) = \Theta(r^{\mathrm{rank}(N) - \min_{a \in G} \mathrm{rank}(\mathrm{Id}_N -
    \tau_a \circ \varphi|_N)})$.
- `wordGrowthFn_virtuallyAbelian_bigTheta`:
  $\beta_G^S(r) = \Theta(r^{\mathrm{rank}(N)})$.
- `infinite_iff_zero_lt_abelianRank`: equivalence between `Infinite G` and `0 < abelianRank N`.
- `hasTwistedConjGrowth_virtuallyAbelian`:
  $\xi_G^S(\varphi) = 1 - \frac{\min_{a \in G} \mathrm{rank}(\mathrm{Id}_N -
    \tau_a \circ \varphi|_N)}{\mathrm{rank}(N)}$.

## Source correspondence

- `main.tex` (Section 3, Theorem 3.7, lines 465–522):
  - `\label{thm:twisted conjugacy growth virtually abelian}`:
    `layerTwistedConjSet`, `layerTwistedConjCard`, `layer_twistedConjGrowth_bigTheta`,
    `twistedConjGrowthFn_virtuallyAbelian_bigTheta`, `wordGrowthFn_virtuallyAbelian_bigTheta`,
    `infinite_iff_zero_lt_abelianRank`, `hasTwistedConjGrowth_virtuallyAbelian`.

## Formalization Notes

None (the non-finiteness assumption `0 < abelianRank N`, i.e., `Infinite G`, is made explicit in
`hasTwistedConjGrowth_virtuallyAbelian` so that $\log \beta_G^S(r)$ does not vanish identically).
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Papers.arxiv_2401_05046

/-! ### Proof of Theorem 3.7 -/

section MainTheoremVirtuallyAbelian

/-- The set $F_G^a(r) = \{[g]_\varphi \mid g \in B_G^S(r),\, g a^{-1} \in N\}$ of twisted
conjugacy classes intersecting `B_G^S(r)` in the coset `N a`. -/
noncomputable def layerTwistedConjSet {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G)
    (S : Finset G) (a : G) (r : ℝ) : Set (MonoidHom.TwistedConjClasses φ) :=
  MonoidHom.TwistedConjClasses.mk φ ''
    {g : G | g ∈ Group.symmUnit (S : Set G) ^ ⌊r⌋₊ ∧ g * a⁻¹ ∈ N}

/-- Definitional unfolding of `layerTwistedConjSet`. -/
theorem layerTwistedConjSet_def {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G)
    (S : Finset G) (a : G) (r : ℝ) :
    layerTwistedConjSet N φ S a r =
      MonoidHom.TwistedConjClasses.mk φ ''
        {g : G | g ∈ Group.symmUnit (S : Set G) ^ ⌊r⌋₊ ∧ g * a⁻¹ ∈ N} := rfl

/-- Real-valued cardinality `#F_G^a(r)` of `layerTwistedConjSet N φ S a r`. -/
noncomputable def layerTwistedConjCard {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G)
    (S : Finset G) (a : G) (r : ℝ) : ℝ :=
  ((layerTwistedConjSet N φ S a r).ncard : ℝ)

/-- Definitional unfolding of `layerTwistedConjCard`. -/
theorem layerTwistedConjCard_def {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G)
    (S : Finset G) (a : G) (r : ℝ) :
    layerTwistedConjCard N φ S a r = ((layerTwistedConjSet N φ S a r).ncard : ℝ) := rfl

/-- Nonnegativity of `layerTwistedConjCard`. -/
theorem layerTwistedConjCard_nonneg {G : Type*} [Group G] (N : Subgroup G) (φ : G →* G)
    (S : Finset G) (a : G) (r : ℝ) :
    0 ≤ layerTwistedConjCard N φ S a r :=
  Nat.cast_nonneg _

private lemma homToMatrix_comp {n : ℕ}
    (ψ₂ ψ₁ : (Fin n → Multiplicative ℤ) →* (Fin n → Multiplicative ℤ)) :
    homToMatrix (ψ₂.comp ψ₁) = homToMatrix ψ₂ * homToMatrix ψ₁ := by
  have h := congrArg homToMatrix (matrixMulHom_mul (homToMatrix ψ₂) (homToMatrix ψ₁))
  simpa only [matrixMulHom_homToMatrix, homToMatrix_matrixMulHom] using h.symm

private lemma homToMatrix_id {n : ℕ} :
    homToMatrix (MonoidHom.id (Fin n → Multiplicative ℤ)) = 1 := by
  rw [← matrixMulHom_one, homToMatrix_matrixMulHom]

private lemma bigTheta_comp_const_mul_pow {f : ℝ → ℝ} {d : ℕ} {c : ℝ} (hc : 0 < c)
    (hf : BigTheta f (fun r ↦ r ^ d)) :
    BigTheta (fun r ↦ f (c * r)) (fun r ↦ r ^ d) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, n₀, hn₀, hbd⟩ := hf
  let N₀ : ℕ := ⌈(n₀ : ℝ) / c⌉₊ + 1
  have hN₀_pos : 0 < N₀ := Nat.succ_pos _
  refine ⟨c₁ * c ^ d, mul_pos hc₁ (pow_pos hc d), c₂ * c ^ d, mul_pos hc₂ (pow_pos hc d),
    N₀, hN₀_pos, fun r hr ↦ ?_⟩
  have hle : (n₀ : ℝ) ≤ c * r := by
    have h1 : (n₀ : ℝ) / c ≤ (N₀ : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    have h2 : (n₀ : ℝ) / c ≤ r := h1.trans hr
    calc (n₀ : ℝ) = c * ((n₀ : ℝ) / c) := (mul_div_cancel₀ _ hc.ne').symm
      _ ≤ c * r := mul_le_mul_of_nonneg_left h2 hc.le
  obtain ⟨hlo, hhi⟩ := hbd (c * r) hle
  dsimp only at hlo hhi ⊢
  rw [mul_pow] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma exists_freeAbelianIso_of_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N] :
    ∃ (T : Finset N) (_ : Subgroup.closure (T : Set N) = ⊤),
      Nonempty (N ≃* (Fin (abelianRank N) → Multiplicative ℤ)) := by
  have hN_fg : Group.FG N := (Group.fg_iff_fg_of_finiteIndex N).mp inferInstance
  obtain ⟨T, hT⟩ := Group.exists_of_isMulFG N
  let instComm : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  obtain ⟨k, _, ⟨e₀⟩⟩ :=
    @CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree N instComm ‹_› T hT
  let ePi : Multiplicative (Fin k → ℤ) ≃* (Fin k → Multiplicative ℤ) :=
    { toFun := fun x i ↦ Multiplicative.ofAdd (Multiplicative.toAdd x i)
      invFun := fun y ↦ Multiplicative.ofAdd fun i ↦ (y i).toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext i; rfl
      map_mul' := fun _ _ ↦ by ext i; rfl }
  let e₁ : N ≃* (Fin k → Multiplicative ℤ) := e₀.trans ePi
  have hrk : abelianRank N = k :=
    (abelianRank_congr_mulEquiv e₁).trans (abelianRank_freeAbelian k)
  let eCast : (Fin k → Multiplicative ℤ) ≃* (Fin (abelianRank N) → Multiplicative ℤ) :=
    { toFun := fun v i ↦ v (Fin.cast hrk i)
      invFun := fun w i ↦ w (Fin.cast hrk.symm i)
      left_inv := fun v ↦ funext fun i ↦ congrArg v (by ext; simp)
      right_inv := fun w ↦ funext fun i ↦ congrArg w (by ext; simp)
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨T, hT, ⟨e₁.trans eCast⟩⟩

private lemma exists_cosetRep_finset {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] :
    ∃ A : Finset G, (1 : G) ∈ A ∧
      (∀ g : G, ∃ a ∈ A, QuotientGroup.mk' N g = QuotientGroup.mk' N a) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, QuotientGroup.mk' N a₁ = QuotientGroup.mk' N a₂ → a₁ = a₂) := by
  classical
  let _ := N.fintypeQuotientOfFiniteIndex
  let rep : G ⧸ N → G := fun q ↦
    if q = 1 then 1 else Classical.choose (QuotientGroup.mk'_surjective N q)
  have hrep_mk : ∀ q : G ⧸ N, QuotientGroup.mk' N (rep q) = q := fun q ↦ by
    dsimp only [rep]
    split_ifs with hq
    · rw [map_one, hq]
    · exact Classical.choose_spec (QuotientGroup.mk'_surjective N q)
  let A : Finset G := Finset.univ.image rep
  refine ⟨A, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by simp [rep]⟩, fun g ↦ ?_, ?_⟩
  · refine ⟨rep (QuotientGroup.mk' N g),
      Finset.mem_image_of_mem rep (Finset.mem_univ _), (hrep_mk _).symm⟩
  · intro a₁ ha₁ a₂ ha₂ hmk
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp ha₂
    rw [hrep_mk, hrep_mk] at hmk
    subst hmk
    rfl

/-- Layer twisted conjugacy growth on a single coset: for any finitely generated group `G`,
normal finite-index torsion-free abelian subgroup `N`, endomorphism `φ` with `N.map φ ≤ N`,
finite generating set `S` of `G`, and `a : G`,
`#F_G^a(r) = Θ(r ^ (abelianRank N - langEndRank N φ hφ a))`. -/
theorem layer_twistedConjGrowth_bigTheta {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N]
    (φ : G →* G) (hφ : N.map φ ≤ N) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (a : G) :
    BigTheta (layerTwistedConjCard N φ S a)
      (fun r ↦ r ^ (abelianRank N - langEndRank N φ hφ a)) := by
  classical
  let k : ℕ := abelianRank N
  let instCommN : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  obtain ⟨T, hT, ⟨e⟩⟩ := exists_freeAbelianIso_of_finiteIndex N
  obtain ⟨A, hA1, hA_cover, _⟩ := exists_cosetRep_finset N
  let ψ_a : (Fin k → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ) :=
    (e.toMonoidHom.comp (twistedEndo N φ hφ a)).comp e.symm.toMonoidHom
  let B : Matrix (Fin k) (Fin k) ℤ := 1 - homToMatrix ψ_a
  have hB_hom : matrixMulHom B = MonoidHom.commLangHom ψ_a := matrixMulHom_one_sub ψ_a
  have hrank_B : B.rank = langEndRank N φ hφ a := by
    have hconj : e.toMonoidHom.comp (@MonoidHom.commLangHom N instCommN (twistedEndo N φ hφ a)) =
        (MonoidHom.commLangHom ψ_a).comp e.toMonoidHom := by
      ext x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MonoidHom.commLangHom_apply, MonoidHom.commutatorMap_apply, map_div,
        ψ_a, MulEquiv.symm_apply_apply]
    rw [← endRank_matrixMulHom B, hB_hom]
    exact (@endRank_conj_mulEquiv N (Fin k → Multiplicative ℤ) instCommN _
      (@MonoidHom.commLangHom N instCommN (twistedEndo N φ hφ a))
      (MonoidHom.commLangHom ψ_a) e hconj).symm
  let E := eSet N φ A a
  let ι := {c : G // c ∈ E}
  let i₀ : ι := ⟨1, one_mem_eSet N φ hA1 a⟩
  let conjEndo : ι → (Fin k → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ) := fun c ↦
    (e.toMonoidHom.comp (MulAut.conjNormal c.1).toMonoidHom).comp e.symm.toMonoidHom
  let conjInvEndo : ι → (Fin k → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ) := fun c ↦
    (e.toMonoidHom.comp (MulAut.conjNormal c.1⁻¹).toMonoidHom).comp e.symm.toMonoidHom
  let M : ι → GL (Fin k) ℤ := fun c ↦
    { val := homToMatrix (conjEndo c)
      inv := homToMatrix (conjInvEndo c)
      val_inv := by
        rw [← homToMatrix_comp]
        have hcomp : (conjEndo c).comp (conjInvEndo c) =
            MonoidHom.id (Fin k → Multiplicative ℤ) := by
          refine MonoidHom.ext fun v ↦ ?_
          simp only [conjEndo, conjInvEndo, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MonoidHom.id_apply, MulEquiv.symm_apply_apply]
          have hsub : (MulAut.conjNormal c.1) ((MulAut.conjNormal c.1⁻¹) (e.symm v)) =
              e.symm v := Subtype.ext (by simp)
          rw [hsub, e.apply_symm_apply]
        rw [hcomp, homToMatrix_id]
      inv_val := by
        rw [← homToMatrix_comp]
        have hcomp : (conjInvEndo c).comp (conjEndo c) =
            MonoidHom.id (Fin k → Multiplicative ℤ) := by
          refine MonoidHom.ext fun v ↦ ?_
          simp only [conjEndo, conjInvEndo, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MonoidHom.id_apply, MulEquiv.symm_apply_apply]
          have hsub : (MulAut.conjNormal c.1⁻¹) ((MulAut.conjNormal c.1) (e.symm v)) =
              e.symm v := Subtype.ext (by simp)
          rw [hsub, e.apply_symm_apply]
        rw [hcomp, homToMatrix_id] }
  have hM₀ : M i₀ = 1 := by
    apply Units.ext
    change homToMatrix (conjEndo i₀) = 1
    have hid : conjEndo i₀ = MonoidHom.id (Fin k → Multiplicative ℤ) := by
      ext v
      simp [conjEndo, i₀]
    rw [hid, homToMatrix_id]
  have hcomm : ∀ c : ι,
      B * (M c : Matrix (Fin k) (Fin k) ℤ) = (M c : Matrix (Fin k) (Fin k) ℤ) * B := by
    intro c
    have hψ_conj : ψ_a.comp (conjEndo c) = (conjEndo c).comp ψ_a := by
      refine MonoidHom.ext fun v ↦ ?_
      simp only [ψ_a, conjEndo, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply]
      have hcomm_sub := DFunLike.congr_fun (twistedEndo_commute_conjNormal N φ hφ c.2) (e.symm v)
      exact congrArg e hcomm_sub
    have hm_conj : homToMatrix ψ_a * homToMatrix (conjEndo c) =
        homToMatrix (conjEndo c) * homToMatrix ψ_a := by
      rw [← homToMatrix_comp, ← homToMatrix_comp, hψ_conj]
    calc B * homToMatrix (conjEndo c)
        = (1 - homToMatrix ψ_a) * homToMatrix (conjEndo c) := rfl
      _ = homToMatrix (conjEndo c) - homToMatrix ψ_a * homToMatrix (conjEndo c) := by
          rw [Matrix.sub_mul, Matrix.one_mul]
      _ = homToMatrix (conjEndo c) - homToMatrix (conjEndo c) * homToMatrix ψ_a := by
          rw [hm_conj]
      _ = homToMatrix (conjEndo c) * (1 - homToMatrix ψ_a) := by
          rw [Matrix.mul_sub, Matrix.mul_one]
  let cVec : ι → (Fin k → Multiplicative ℤ) := fun c ↦
    e ((MulAut.conjNormal a ⟨phiTwisted φ a c.1, phiTwisted_mem_of_mem_eSet N φ c.2⟩)⁻¹)
  have hc₀ : cVec i₀ = 1 := by
    dsimp only [cVec, i₀]
    have hphi1 : (⟨phiTwisted φ a 1, phiTwisted_mem_of_mem_eSet N φ (one_mem_eSet N φ hA1 a)⟩ : N)
        = 1 := Subtype.ext (phiTwisted_one φ a)
    rw [hphi1, map_one, inv_one, map_one]
  let T_e : Finset (Fin k → Multiplicative ℤ) := T.image e
  have hT_e : Subgroup.closure (T_e : Set (Fin k → Multiplicative ℤ)) = ⊤ := by
    have himg : (⇑e '' (T : Set N)) = (e.toMonoidHom '' (T : Set N)) := rfl
    rw [Finset.coe_image, himg, ← MonoidHom.map_closure e.toMonoidHom (T : Set N), hT,
      Subgroup.map_top_of_surjective _ e.surjective]
  have hlayerA_θ : BigTheta (layerACard B M cVec T_e)
      (fun r ↦ r ^ (abelianRank N - langEndRank N φ hφ a)) := by
    rw [← hrank_B]
    exact layerACard_bigTheta_finite i₀ B M hM₀ hcomm cVec hc₀ hT_e
  let FNa : ℝ → Set (MonoidHom.TwistedConjClasses φ) := fun r ↦
    MonoidHom.TwistedConjClasses.mk φ ''
      (rightMulMap N a '' (closedBall T r : Set N))
  have hFNa_fin : ∀ r : ℝ, (FNa r).Finite := fun r ↦
    ((Finset.finite_toSet (closedBall T r)).image _).image _
  have hlayer_fin : ∀ r : ℝ, (layerASet B M cVec T_e r).Finite := fun r ↦ by
    obtain ⟨c₁, hc₁, _, _, n₀, hn₀, hbd⟩ := hlayerA_θ
    let m : ℕ := max ⌈r⌉₊ n₀
    have hm_pos : (0 : ℝ) < (m : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hn₀ (le_max_right _ _))
    have hpos : 0 < layerACard B M cVec T_e (m : ℝ) :=
      lt_of_lt_of_le (mul_pos hc₁ (pow_pos hm_pos _))
        (hbd (m : ℝ) (Nat.cast_le.mpr (le_max_right _ _))).1
    rw [layerACard_def, Nat.cast_pos] at hpos
    have hrm : r ≤ (m : ℝ) :=
      (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_left _ _))
    exact (Set.finite_of_ncard_pos hpos).subset (layerASet_mono B M cVec T_e hrm)
  have hFNa_card_bounds : ∀ r : ℝ,
      layerACard B M cVec T_e r / (Fintype.card ι : ℝ) ≤ ((FNa r).ncard : ℝ) ∧
      ((FNa r).ncard : ℝ) ≤ layerACard B M cVec T_e r := by
    intro r
    let h_mk : N → (Fin k → Multiplicative ℤ) ⧸ (matrixMulHom B).range :=
      fun x ↦ QuotientGroup.mk (e x)
    have h_conj_to_quot : ∀ x y : N,
        MonoidHom.IsTwistedConj φ (rightMulMap N a x) (rightMulMap N a y) ↔
          ∃ c : ι, h_mk x = QuotientGroup.mk (matrixMulHom (M c : Matrix (Fin k) (Fin k) ℤ) (e y) *
            cVec c) := by
      intro x y
      rw [isTwistedConj_rightMulMap_iff N φ hφ hA_cover a x y]
      constructor
      · rintro ⟨c, hcE, hcphi, z, rfl⟩
        refine ⟨⟨c, hcE⟩, ?_⟩
        rw [QuotientGroup.eq]
        have hM_val : matrixMulHom (M ⟨c, hcE⟩ : Matrix (Fin k) (Fin k) ℤ) (e y) =
            e (MulAut.conjNormal c y) := by
          change matrixMulHom (homToMatrix (conjEndo ⟨c, hcE⟩)) (e y) = _
          rw [matrixMulHom_homToMatrix]
          simp [conjEndo]
        have hc_val : cVec ⟨c, hcE⟩ =
            e ((MulAut.conjNormal a ⟨phiTwisted φ a c, hcphi⟩)⁻¹) := rfl
        have hz_range : e (z * (twistedEndo N φ hφ a z)⁻¹) ∈ (matrixMulHom B).range := by
          rw [hB_hom]
          refine ⟨e z, ?_⟩
          change (e z) * (ψ_a (e z))⁻¹ = e (z * (twistedEndo N φ hφ a z)⁻¹)
          rw [map_mul, map_inv]
          congr 2
          simp [ψ_a]
        rw [hM_val, hc_val, ← map_mul, ← map_inv, ← map_mul]
        let p : N := MulAut.conjNormal c y * (MulAut.conjNormal a ⟨phiTwisted φ a c, hcphi⟩)⁻¹
        let q : N := z * (twistedEndo N φ hφ a z)⁻¹
        have hpq : (p * q)⁻¹ * p = q⁻¹ := by
          rw [mul_inv_rev]
          calc q⁻¹ * p⁻¹ * p = q⁻¹ * (p⁻¹ * p) := mul_assoc _ _ _
            _ = q⁻¹ * 1 := by rw [inv_mul_cancel]
            _ = q⁻¹ := mul_one _
        change e ((p * q)⁻¹ * p) ∈ (matrixMulHom B).range
        rw [hpq, map_inv]
        exact Subgroup.inv_mem _ hz_range
      · rintro ⟨c, hc_mk⟩
        have hcphi : phiTwisted φ a c.1 ∈ N := phiTwisted_mem_of_mem_eSet N φ c.2
        have hM_val : matrixMulHom (M c : Matrix (Fin k) (Fin k) ℤ) (e y) =
            e (MulAut.conjNormal c.1 y) := by
          change matrixMulHom (homToMatrix (conjEndo c)) (e y) = _
          rw [matrixMulHom_homToMatrix]
          simp [conjEndo]
        have hc_val : cVec c =
            e ((MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹) := rfl
        rw [QuotientGroup.eq, hM_val, hc_val, ← map_mul] at hc_mk
        rw [hB_hom] at hc_mk
        obtain ⟨u, hu⟩ := hc_mk
        let z : N := e.symm u
        have hz_eq : u = e z := (e.apply_symm_apply u).symm
        have hu' : u * (ψ_a u)⁻¹ =
            (e x)⁻¹ * e (MulAut.conjNormal c.1 y *
              (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹) := hu
        have hψz : ψ_a (e z) = e (twistedEndo N φ hφ a z) := by simp [ψ_a]
        have hu_mul : e (z⁻¹ * (twistedEndo N φ hφ a z⁻¹)⁻¹) =
            (e (MulAut.conjNormal c.1 y *
              (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹))⁻¹ * e x := by
          have h_inv_tz : (twistedEndo N φ hφ a z⁻¹)⁻¹ = twistedEndo N φ hφ a z := by
            rw [map_inv, inv_inv]
          rw [map_mul, map_inv, h_inv_tz, ← hψz, ← hz_eq]
          calc u⁻¹ * ψ_a u = (u * (ψ_a u)⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
            _ = ((e x)⁻¹ * e (MulAut.conjNormal c.1 y *
                (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹))⁻¹ := congrArg Inv.inv hu'
            _ = (e (MulAut.conjNormal c.1 y *
                (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹))⁻¹ * e x := by
                rw [mul_inv_rev, inv_inv]
        have hN_eq : z⁻¹ * (twistedEndo N φ hφ a z⁻¹)⁻¹ =
            (MulAut.conjNormal c.1 y *
              (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹)⁻¹ * x := by
          apply e.injective
          calc e (z⁻¹ * (twistedEndo N φ hφ a z⁻¹)⁻¹)
              = (e (MulAut.conjNormal c.1 y *
                  (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹))⁻¹ * e x := hu_mul
            _ = e ((MulAut.conjNormal c.1 y *
                  (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹)⁻¹ * x) := by
                rw [← map_inv, ← map_mul]
        refine ⟨c.1, c.2, hcphi, z⁻¹, ?_⟩
        calc x = (MulAut.conjNormal c.1 y *
                (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹) *
                ((MulAut.conjNormal c.1 y *
                  (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹)⁻¹ * x) :=
              (mul_inv_cancel_left _ _).symm
          _ = MulAut.conjNormal c.1 y *
                (MulAut.conjNormal a ⟨phiTwisted φ a c.1, hcphi⟩)⁻¹ *
                (z⁻¹ * (twistedEndo N φ hφ a z⁻¹)⁻¹) := by rw [← hN_eq]
    have h_layerA_eq_N : ∀ q : (Fin k → Multiplicative ℤ) ⧸ (matrixMulHom B).range,
        q ∈ layerASet B M cVec T_e r ↔
          ∃ x : N, h_mk x = q ∧ ∃ c : ι, ∃ y ∈ closedBall T r,
            h_mk y = QuotientGroup.mk (matrixMulHom (M c : Matrix (Fin k) (Fin k) ℤ) (e x) *
              cVec c) := by
      have hsymm_e : e '' Group.symmUnit (T : Set N) = Group.symmUnit (e '' (T : Set N)) := by
        ext v
        simp only [Set.mem_image, Group.mem_symmUnit_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw | hw | rfl, rfl⟩
          · exact Or.inl ⟨w, hw, rfl⟩
          · exact Or.inr (Or.inl ⟨w⁻¹, hw, map_inv e w⟩)
          · exact Or.inr (Or.inr (map_one e))
        · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, hv⟩ | rfl)
          · exact ⟨w, Or.inl hw, rfl⟩
          · exact ⟨w⁻¹, Or.inr (Or.inl (by simpa using hw)), by rw [map_inv, hv, inv_inv]⟩
          · exact ⟨1, Or.inr (Or.inr rfl), map_one e⟩
      have hpow_e : ∀ m : ℕ, e '' (Group.symmUnit (T : Set N) ^ m) =
          Group.symmUnit (e '' (T : Set N)) ^ m := fun m ↦ by
        induction m with
        | zero => ext v; simp [Set.mem_one]
        | succ m ih =>
          have hmul_img :
              e '' (Group.symmUnit (T : Set N) ^ m * Group.symmUnit (T : Set N)) =
                (e '' (Group.symmUnit (T : Set N) ^ m)) * (e '' Group.symmUnit (T : Set N)) := by
            ext v
            simp only [Set.mem_image, Set.mem_mul]
            refine ⟨?_, ?_⟩
            · rintro ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, rfl⟩
              exact ⟨e w₁, ⟨w₁, hw₁, rfl⟩, e w₂, ⟨w₂, hw₂, rfl⟩, (map_mul e w₁ w₂).symm⟩
            · rintro ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
              exact ⟨w₁ * w₂, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, map_mul e w₁ w₂⟩
          change e '' (Group.symmUnit (T : Set N) ^ m * Group.symmUnit (T : Set N)) =
            Group.symmUnit (e '' (T : Set N)) ^ m * Group.symmUnit (e '' (T : Set N))
          rw [hmul_img, ih, hsymm_e]
      intro q
      simp only [mem_layerASet_iff, h_mk]
      constructor
      · rintro ⟨x', hx', c, y', hy', hyq⟩
        refine ⟨e.symm x', ?_, c, e.symm y', ?_, ?_⟩
        · simpa using hx'
        · rw [closedBall_def, Group.mem_wordBall_iff, hT, and_iff_right (Subgroup.mem_top _)]
          rw [Finset.coe_image, ← hpow_e] at hy'
          obtain ⟨w, hw, hwe⟩ := hy'
          simpa [← hwe] using Group.wordLength_le_of_mem_symmUnit_pow hw
        · have hyq1 : (QuotientGroup.mk y' :
              (Fin k → Multiplicative ℤ) ⧸ (matrixMulHom B).range) =
              QuotientGroup.mk (matrixMulHom (M c : Matrix (Fin k) (Fin k) ℤ) x' * cVec c) :=
            hyq
          have he1 : e (e.symm x') = x' := e.apply_symm_apply x'
          have he2 : e (e.symm y') = y' := e.apply_symm_apply y'
          rw [he1, he2]
          exact hyq1
      · rintro ⟨x, hx, c, y, hy, hyq⟩
        refine ⟨e x, hx, c, e y, ?_, hyq⟩
        rw [closedBall_def, Group.mem_wordBall_iff] at hy
        rw [Finset.coe_image, ← hpow_e]
        exact ⟨y, Group.mem_symmUnit_pow_of_wordLength_le (hT ▸ Subgroup.mem_top y) hy.2, rfl⟩
    refine ⟨?_, ?_⟩
    · have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
        have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
        exact Nat.cast_pos.mpr hpos
      rw [div_le_iff₀ hι_pos, layerACard_def]
      have hcard_le : (layerASet B M cVec T_e r).ncard ≤ Fintype.card ι * (FNa r).ncard := by
        let repOfCl : FNa r → N := fun cl ↦
          Classical.choose (by
            obtain ⟨_, ⟨y, hy, rfl⟩, hcl⟩ := cl.2
            exact ⟨y, hy, hcl⟩ : ∃ y : N, y ∈ closedBall T r ∧
              MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a y) = cl.1)
        have hrepOfCl : ∀ cl : FNa r, repOfCl cl ∈ closedBall T r ∧
            MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a (repOfCl cl)) = cl.1 := fun cl ↦
          Classical.choose_spec (by
            obtain ⟨_, ⟨y, hy, rfl⟩, hcl⟩ := cl.2
            exact ⟨y, hy, hcl⟩ : ∃ y : N, y ∈ closedBall T r ∧
              MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a y) = cl.1)
        let pi1 : ι × FNa r → (Fin k → Multiplicative ℤ) ⧸ (matrixMulHom B).range := fun p ↦
          QuotientGroup.mk (matrixMulHom (M p.1 : Matrix (Fin k) (Fin k) ℤ)
            (e (repOfCl p.2)) * cVec p.1)
        have hpi1_sub : layerASet B M cVec T_e r ⊆ Set.range pi1 := by
          intro q hq
          obtain ⟨x, hx, c, y, hy, hyq⟩ := (h_layerA_eq_N q).mp hq
          have h_conj_xy : MonoidHom.IsTwistedConj φ (rightMulMap N a y) (rightMulMap N a x) := by
            rw [h_conj_to_quot y x]
            exact ⟨c, hyq⟩
          let cl : FNa r := ⟨MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a y),
            ⟨rightMulMap N a y, ⟨y, hy, rfl⟩, rfl⟩⟩
          let z : N := repOfCl cl
          have h_conj_xz : MonoidHom.IsTwistedConj φ (rightMulMap N a x) (rightMulMap N a z) := by
            refine h_conj_xy.symm.trans ?_
            rw [← MonoidHom.TwistedConjClasses.mk_eq_mk_iff]
            exact (hrepOfCl cl).2.symm
          rw [h_conj_to_quot x z] at h_conj_xz
          obtain ⟨d, hd⟩ := h_conj_xz
          refine ⟨(d, cl), ?_⟩
          dsimp only [pi1]
          rw [← hd, ← hx]
        let instFinFNa : Finite (FNa r) := (hFNa_fin r).to_subtype
        let instFintypeProd : Fintype (ι × FNa r) := Fintype.ofFinite _
        let instFintypeFNa : Fintype (FNa r) := Fintype.ofFinite _
        have hnc1 : (layerASet B M cVec T_e r).ncard ≤ (Finset.univ.image pi1 : Finset _).card := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
          intro q hq
          obtain ⟨p, hp⟩ := hpi1_sub hq
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
        have hnc2 : (Finset.univ.image pi1).card ≤ Fintype.card (ι × FNa r) :=
          (Finset.card_image_le).trans (by rw [Finset.card_univ])
        have hcard_prod : @Fintype.card (ι × FNa r) instFintypeProd =
            Fintype.card ι * (FNa r).ncard := by
          rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_eq_fintype_card,
            Nat.card_coe_set_eq]
        exact hnc1.trans (hnc2.trans_eq hcard_prod)
      exact_mod_cast (mul_comm (Fintype.card ι) (FNa r).ncard ▸ hcard_le)
    · rw [layerACard_def]
      let BTr : Set N := (closedBall T r : Set N)
      let pi2 : BTr → (Fin k → Multiplicative ℤ) ⧸ (matrixMulHom B).range := fun y ↦
        QuotientGroup.mk (e y.1)
      have h_fact : ∀ y₁ y₂ : BTr, pi2 y₁ = pi2 y₂ →
          MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a y₁.1) =
            MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a y₂.1) := by
        intro y₁ y₂ hpi
        rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, h_conj_to_quot y₁.1 y₂.1]
        refine ⟨i₀, ?_⟩
        rw [hM₀, hc₀, Units.val_one, matrixMulHom_one, MonoidHom.id_apply, mul_one]
        exact hpi
      let g : Set.range pi2 → FNa r := fun q ↦ by
        let y := Classical.choose q.2
        exact ⟨MonoidHom.TwistedConjClasses.mk φ (rightMulMap N a y.1),
          ⟨rightMulMap N a y.1, ⟨y.1, y.2, rfl⟩, rfl⟩⟩
      have hg_surj : Function.Surjective g := by
        rintro ⟨cl, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨⟨pi2 ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, Subtype.ext ?_⟩
        dsimp only [g]
        let y' := Classical.choose (⟨⟨y, hy⟩, rfl⟩ : ∃ x : BTr, pi2 x = pi2 ⟨y, hy⟩)
        have hy' : pi2 y' = pi2 ⟨y, hy⟩ :=
          Classical.choose_spec (⟨⟨y, hy⟩, rfl⟩ : ∃ x : BTr, pi2 x = pi2 ⟨y, hy⟩)
        exact h_fact y' ⟨y, hy⟩ hy'
      have hsub_layer : Set.range pi2 ⊆ layerASet B M cVec T_e r := by
        rintro q ⟨⟨y, hy⟩, rfl⟩
        rw [h_layerA_eq_N]
        refine ⟨y, rfl, i₀, y, hy, ?_⟩
        rw [hM₀, hc₀, Units.val_one, matrixMulHom_one, MonoidHom.id_apply, mul_one]
      have hfin_range : (Set.range pi2).Finite := (hlayer_fin r).subset hsub_layer
      let _ : Finite (Set.range pi2) := hfin_range.to_subtype
      let _ : Finite (FNa r) := (hFNa_fin r).to_subtype
      let _ : Fintype (Set.range pi2) := Fintype.ofFinite _
      let _ : Fintype (FNa r) := Fintype.ofFinite _
      have hnc_surj : (FNa r).ncard ≤ (Set.range pi2).ncard := by
        rw [← Nat.card_coe_set_eq (FNa r), ← Nat.card_coe_set_eq (Set.range pi2),
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_surjective g hg_surj
      exact_mod_cast hnc_surj.trans (Set.ncard_le_ncard hsub_layer (hlayer_fin r))
  obtain ⟨r₀, hr₀_nn, c₁, hc₁_pos, c₂, hc₂_pos, hsand⟩ :=
    rightMulMap_ball_sandwich hS hT a
  have hlayer_sub : ∀ r ≥ r₀,
      FNa (c₁ * r) ⊆ layerTwistedConjSet N φ S a r ∧
      layerTwistedConjSet N φ S a r ⊆ FNa (c₂ * r) := fun r hr ↦ by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hxB, hxr⟩ := (hsand r hr).1 ⟨x, hx, rfl⟩
      rw [Finset.mem_coe, closedBall_def, Group.mem_wordBall_iff, hS,
        and_iff_right (Subgroup.mem_top _)] at hxB
      have hball : rightMulMap N a x ∈ Group.symmUnit (S : Set G) ^ ⌊r⌋₊ :=
        Group.mem_symmUnit_pow_of_wordLength_le (hS ▸ Subgroup.mem_top _) hxB
      have hcoset : rightMulMap N a x * a⁻¹ ∈ N := by
        rw [rightMulMap_apply, mul_inv_cancel_right]; exact x.2
      exact ⟨rightMulMap N a x, ⟨hball, hcoset⟩, rfl⟩
    · rintro _ ⟨y, ⟨hyB, hyN⟩, rfl⟩
      have hyB' : y ∈ (closedBall S r : Set G) := by
        rw [Finset.mem_coe, closedBall_def, Group.mem_wordBall_iff, hS,
          and_iff_right (Subgroup.mem_top _)]
        exact Group.wordLength_le_of_mem_symmUnit_pow hyB
      have hy_ran : y ∈ Set.range (rightMulMap N a) := by
        rw [range_rightMulMap]; exact hyN
      obtain ⟨x, hx, hxy⟩ := (hsand r hr).2 ⟨hyB', hy_ran⟩
      exact ⟨y, ⟨x, hx, hxy⟩, rfl⟩
  have hsand_card : ∀ r ≥ r₀,
      layerACard B M cVec T_e (c₁ * r) / (Fintype.card ι : ℝ) ≤ layerTwistedConjCard N φ S a r ∧
      layerTwistedConjCard N φ S a r ≤ layerACard B M cVec T_e (c₂ * r) := fun r hr ↦ by
    have hfin_G : (layerTwistedConjSet N φ S a r).Finite :=
      (hFNa_fin (c₂ * r)).subset (hlayer_sub r hr).2
    have h1 : ((FNa (c₁ * r)).ncard : ℝ) ≤ layerTwistedConjCard N φ S a r := by
      rw [layerTwistedConjCard_def]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard (hlayer_sub r hr).1 hfin_G)
    have h2 : layerTwistedConjCard N φ S a r ≤ ((FNa (c₂ * r)).ncard : ℝ) := by
      rw [layerTwistedConjCard_def]
      exact Nat.cast_le.mpr (Set.ncard_le_ncard (hlayer_sub r hr).2 (hFNa_fin (c₂ * r)))
    exact ⟨(hFNa_card_bounds (c₁ * r)).1.trans h1, h2.trans (hFNa_card_bounds (c₂ * r)).2⟩
  have hθ₁ : BigTheta (fun r ↦ layerACard B M cVec T_e (c₁ * r) / (Fintype.card ι : ℝ))
      (fun r ↦ r ^ (abelianRank N - langEndRank N φ hφ a)) := by
    obtain ⟨d₁, hd₁, d₂, hd₂, n₀, hn₀, hbd⟩ := bigTheta_comp_const_mul_pow hc₁_pos hlayerA_θ
    have hι_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
    refine ⟨d₁ / Fintype.card ι, div_pos hd₁ hι_pos, d₂ / Fintype.card ι, div_pos hd₂ hι_pos,
      n₀, hn₀, fun r hr ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hbd r hr
    exact ⟨by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hlo hι_pos.le,
      by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hhi hι_pos.le⟩
  have hθ₂ : BigTheta (fun r ↦ layerACard B M cVec T_e (c₂ * r))
      (fun r ↦ r ^ (abelianRank N - langEndRank N φ hφ a)) :=
    bigTheta_comp_const_mul_pow hc₂_pos hlayerA_θ
  obtain ⟨a₁, ha₁, _, _, n₁, hn₁, hbd₁⟩ := hθ₁
  obtain ⟨_, _, b₂, hb₂, n₂, hn₂, hbd₂⟩ := hθ₂
  let N₀ : ℕ := max (⌈r₀⌉₊ + 1) (max n₁ n₂)
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le hn₁ ((le_max_left n₁ n₂).trans (le_max_right _ _))
  refine ⟨a₁, ha₁, b₂, hb₂, N₀, hN₀_pos, fun r hr ↦ ?_⟩
  have hr_r₀ : r₀ ≤ r :=
    (Nat.le_ceil r₀).trans ((Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_left _ _))).trans hr)
  have hr_n₁ : (n₁ : ℝ) ≤ r :=
    (Nat.cast_le.mpr ((le_max_left n₁ n₂).trans (le_max_right _ _))).trans hr
  have hr_n₂ : (n₂ : ℝ) ≤ r :=
    (Nat.cast_le.mpr ((le_max_right n₁ n₂).trans (le_max_right _ _))).trans hr
  exact ⟨(hbd₁ r hr_n₁).1.trans (hsand_card r hr_r₀).1,
    (hsand_card r hr_r₀).2.trans (hbd₂ r hr_n₂).2⟩

/-- Twisted conjugacy growth of finitely generated virtually abelian groups: for any finitely
generated virtually abelian group `G`, normal finite-index torsion-free abelian subgroup `N`,
endomorphism `φ : G →* G` with `N.map φ ≤ N`, and finite generating set `S` of `G`,
`f_R^S(r) = Θ(r ^ (abelianRank N - minLangEndRank N φ hφ))`. -/
theorem twistedConjGrowthFn_virtuallyAbelian_bigTheta {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N]
    (φ : G →* G) (hφ : N.map φ ≤ N) {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    BigTheta (twistedConjGrowthFn φ S)
      (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) := by
  classical
  obtain ⟨A, hA1, hA_cover, _⟩ := exists_cosetRep_finset N
  have hA_ne : A.Nonempty := ⟨1, hA1⟩
  have h_layer_union : ∀ r : ℝ,
      (MonoidHom.TwistedConjClasses.mk φ '' (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)) =
        ⋃ a ∈ A, layerTwistedConjSet N φ S a r := by
    intro r
    ext q
    simp only [Set.mem_image, Set.mem_iUnion, layerTwistedConjSet_def, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · rintro ⟨g, hgB, rfl⟩
      obtain ⟨a, haA, hga⟩ := hA_cover g
      have hga' : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g := hga.symm
      rw [QuotientGroup.eq] at hga'
      have hinv : g * a⁻¹ ∈ N := by
        have hc := hN.conj_mem (a⁻¹ * g) hga' a
        simpa [mul_assoc] using hc
      exact ⟨a, haA, g, ⟨hgB, hinv⟩, rfl⟩
    · rintro ⟨a, _, g, ⟨hgB, _⟩, rfl⟩
      exact ⟨g, hgB, rfl⟩
  let deg : G → ℕ := fun a ↦ abelianRank N - langEndRank N φ hφ a
  have h_sup : A.sup' hA_ne deg = abelianRank N - minLangEndRank N φ hφ := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro a _
      exact Nat.sub_le_sub_left (minLangEndRank_le N φ hφ a) _
    · obtain ⟨g, hg⟩ := exists_langEndRank_eq_minLangEndRank N φ hφ
      obtain ⟨a, haA, hga⟩ := hA_cover g
      have ha_eq : langEndRank N φ hφ a = minLangEndRank N φ hφ := by
        rw [← langEndRank_eq_of_mk'_eq N φ hφ hga, hg]
      rw [← ha_eq]
      exact Finset.le_sup' deg haA
  have h_layer_θ : ∀ a ∈ A, BigTheta (layerTwistedConjCard N φ S a) (fun r ↦ r ^ deg a) :=
    fun a _ ↦ layer_twistedConjGrowth_bigTheta N φ hφ hS a
  have h_sum_θ : BigTheta (fun r ↦ ∑ a ∈ A, layerTwistedConjCard N φ S a r)
      (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) := by
    rw [← h_sup]
    exact BigTheta.sum_finset_pow hA_ne h_layer_θ
  have h_max_θ : BigTheta (fun r ↦ (A.sup' hA_ne fun a ↦ layerTwistedConjCard N φ S a r))
      (fun r ↦ r ^ (abelianRank N - minLangEndRank N φ hφ)) := by
    obtain ⟨g₀, hg₀⟩ := exists_langEndRank_eq_minLangEndRank N φ hφ
    obtain ⟨a₀, ha₀A, hga₀⟩ := hA_cover g₀
    have ha₀_eq : deg a₀ = abelianRank N - minLangEndRank N φ hφ := by
      dsimp only [deg]
      rw [← langEndRank_eq_of_mk'_eq N φ hφ hga₀, hg₀]
    obtain ⟨d₁, hd₁, _, _, n₁, hn₁, hbd₁⟩ := ha₀_eq ▸ h_layer_θ a₀ ha₀A
    obtain ⟨_, _, d₂, hd₂, n₂, hn₂, hbd₂⟩ := h_sum_θ
    refine ⟨d₁, hd₁, d₂, hd₂, max n₁ n₂, lt_of_lt_of_le hn₁ (le_max_left _ _), fun r hr ↦ ?_⟩
    have hr1 : (n₁ : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
    have hr2 : (n₂ : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_right _ _)) hr
    have hlo : d₁ * r ^ (abelianRank N - minLangEndRank N φ hφ) ≤
        A.sup' hA_ne fun a ↦ layerTwistedConjCard N φ S a r :=
      (hbd₁ r hr1).1.trans (Finset.le_sup' (fun a ↦ layerTwistedConjCard N φ S a r) ha₀A)
    have hhi : (A.sup' hA_ne fun a ↦ layerTwistedConjCard N φ S a r) ≤
        d₂ * r ^ (abelianRank N - minLangEndRank N φ hφ) := by
      have hsup_le : (A.sup' hA_ne fun a ↦ layerTwistedConjCard N φ S a r) ≤
          ∑ a ∈ A, layerTwistedConjCard N φ S a r := by
        rw [Finset.sup'_le_iff]
        intro a ha
        exact Finset.single_le_sum (fun b _ ↦ layerTwistedConjCard_nonneg N φ S b r) ha
      exact hsup_le.trans (hbd₂ r hr2).2
    exact ⟨hlo, hhi⟩
  have h_bounds : ∀ r : ℝ,
      (A.sup' hA_ne fun a ↦ layerTwistedConjCard N φ S a r) ≤ twistedConjGrowthFn φ S r ∧
      twistedConjGrowthFn φ S r ≤ ∑ a ∈ A, layerTwistedConjCard N φ S a r := by
    intro r
    have hfin_ball : (Group.symmUnit (S : Set G) ^ ⌊r⌋₊).Finite := by
      rw [← Group.coe_wordBall]; exact Finset.finite_toSet _
    have hfin_F : (MonoidHom.TwistedConjClasses.mk φ ''
        (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)).Finite := hfin_ball.image _
    have h_eq : twistedConjGrowthFn φ S r =
        ((MonoidHom.TwistedConjClasses.mk φ '' (Group.symmUnit (S : Set G) ^ ⌊r⌋₊)).ncard : ℝ) :=
      by rw [twistedConjGrowthFn_def, twistedConjGrowthNat_def]
    refine ⟨?_, ?_⟩
    · rw [Finset.sup'_le_iff]
      intro a ha
      rw [layerTwistedConjCard_def, h_eq]
      refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ hfin_F)
      rw [h_layer_union r]
      intro q hq
      exact Set.mem_iUnion₂.mpr ⟨a, ha, hq⟩
    · rw [h_eq, h_layer_union r]
      have h_nc : ∀ s : Finset G,
          (⋃ a ∈ s, layerTwistedConjSet N φ S a r).ncard ≤
            ∑ a ∈ s, (layerTwistedConjSet N φ S a r).ncard := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      have h_nc' : ((⋃ a ∈ A, layerTwistedConjSet N φ S a r).ncard : ℝ) ≤
          ∑ a ∈ A, layerTwistedConjCard N φ S a r := by
        have hle := (Nat.cast_le (α := ℝ)).mpr (h_nc A)
        simpa only [Nat.cast_sum, layerTwistedConjCard_def] using hle
      exact h_nc'
  obtain ⟨c₁, hc₁, _, _, n₁, hn₁, hbd₁⟩ := h_max_θ
  obtain ⟨_, _, c₂, hc₂, n₂, hn₂, hbd₂⟩ := h_sum_θ
  refine ⟨c₁, hc₁, c₂, hc₂, max n₁ n₂, lt_of_lt_of_le hn₁ (le_max_left _ _), fun r hr ↦ ?_⟩
  have hr1 : (n₁ : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_left _ _)) hr
  have hr2 : (n₂ : ℝ) ≤ r := le_trans (Nat.cast_le.mpr (le_max_right _ _)) hr
  exact ⟨(hbd₁ r hr1).1.trans (h_bounds r).1, (h_bounds r).2.trans (hbd₂ r hr2).2⟩

/-- Word growth of finitely generated virtually abelian groups: for any finitely generated
virtually abelian group `G`, normal finite-index torsion-free abelian subgroup `N`, and finite
generating set `S` of `G`, `β_G^S(r) = Θ(r ^ (abelianRank N))`. -/
theorem wordGrowthFn_virtuallyAbelian_bigTheta {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [hN : N.Normal] [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    BigTheta (wordGrowthFn S) (fun r ↦ r ^ abelianRank N) := by
  classical
  let instComm : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  obtain ⟨T, hT, _⟩ := exists_freeAbelianIso_of_finiteIndex N
  have hN_θ : BigTheta (wordGrowthFn T) (fun r ↦ r ^ abelianRank N) := by
    rw [abelianRank_def]
    exact @wordGrowthFn_commGroup_torsionFree_bigTheta N instComm ‹_› T hT
  obtain ⟨A, hA1, hA_cover, _⟩ := exists_cosetRep_finset N
  have hA_ne : A.Nonempty := ⟨1, hA1⟩
  let layerBall : ℝ → G → Finset G := fun r a ↦
    (closedBall S r).filter fun g ↦ g * a⁻¹ ∈ N
  have h_layer_card : ∀ a : G, ∃ r₀ ≥ 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ r ≥ r₀,
      wordGrowthFn T (c₁ * r) ≤ ((layerBall r a).card : ℝ) ∧
      ((layerBall r a).card : ℝ) ≤ wordGrowthFn T (c₂ * r) := by
    intro a
    obtain ⟨r₀, hr₀_nn, c₁, hc₁_pos, c₂, hc₂_pos, hsand⟩ :=
      rightMulMap_ball_sandwich hS hT a
    refine ⟨r₀, hr₀_nn, c₁, hc₁_pos, c₂, hc₂_pos, fun r hr ↦ ?_⟩
    have hB_a_coe : (layerBall r a : Set G) =
        (closedBall S r : Set G) ∩ Set.range (rightMulMap N a) := by
      ext g
      simp only [layerBall, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Set.mem_inter_iff,
        range_rightMulMap]
    have h1 : rightMulMap N a '' (closedBall T (c₁ * r) : Set N) ⊆ (layerBall r a : Set G) := by
      rw [hB_a_coe]; exact (hsand r hr).1
    have h2 : (layerBall r a : Set G) ⊆ rightMulMap N a '' (closedBall T (c₂ * r) : Set N) := by
      rw [hB_a_coe]; exact (hsand r hr).2
    have hc1 : (closedBall T (c₁ * r)).card ≤ (layerBall r a).card := by
      rw [← Set.ncard_coe_finset (closedBall T (c₁ * r)), ← Set.ncard_coe_finset (layerBall r a),
        ← Set.ncard_image_of_injective (closedBall T (c₁ * r) : Set N) (rightMulMap_injective N a)]
      exact Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    have hc2 : (layerBall r a).card ≤ (closedBall T (c₂ * r)).card := by
      rw [← Set.ncard_coe_finset (closedBall T (c₂ * r)), ← Set.ncard_coe_finset (layerBall r a),
        ← Set.ncard_image_of_injective (closedBall T (c₂ * r) : Set N) (rightMulMap_injective N a)]
      exact Set.ncard_le_ncard h2 ((Finset.finite_toSet _).image _)
    rw [wordGrowthFn_eq_card_closedBall, wordGrowthFn_eq_card_closedBall]
    exact ⟨by exact_mod_cast hc1, by exact_mod_cast hc2⟩
  obtain ⟨r₀, hr₀_nn, c₁, hc₁_pos, _, _, hsand1⟩ := h_layer_card 1
  have hθ_lo : BigTheta (fun r ↦ wordGrowthFn T (c₁ * r)) (fun r ↦ r ^ abelianRank N) :=
    bigTheta_comp_const_mul_pow hc₁_pos hN_θ
  have h_sum_θ : ∀ a ∈ A, ∃ c₂a > 0, ∃ r₀a ≥ 0, ∀ r ≥ r₀a,
      ((layerBall r a).card : ℝ) ≤ wordGrowthFn T (c₂a * r) := fun a _ ↦ by
    obtain ⟨r₀a, hr₀a_nn, _, _, c₂a, hc₂a_pos, hbd_a⟩ := h_layer_card a
    exact ⟨c₂a, hc₂a_pos, r₀a, hr₀a_nn, fun r hr ↦ (hbd_a r hr).2⟩
  choose c₂a hc₂a_pos r₀a hr₀a_nn hbd_a using h_sum_θ
  let cMax : ℝ := max 1 (A.sup' hA_ne fun a ↦ if ha : a ∈ A then c₂a a ha else 1)
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hθ_hi_max : BigTheta (fun r ↦ wordGrowthFn T (cMax * r)) (fun r ↦ r ^ abelianRank N) :=
    bigTheta_comp_const_mul_pow hcMax_pos hN_θ
  obtain ⟨d₁, hd₁, _, _, n₁, hn₁, hbd₁⟩ := hθ_lo
  obtain ⟨_, _, d₂, hd₂, n₂, hn₂, hbd₂⟩ := hθ_hi_max
  let r₀Max : ℝ := max r₀ (A.sup' hA_ne fun a ↦ if ha : a ∈ A then r₀a a ha else 0)
  let N₀ : ℕ := max (⌈r₀Max⌉₊ + 1) (max n₁ n₂)
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le hn₁ ((le_max_left n₁ n₂).trans (le_max_right _ _))
  refine ⟨d₁, hd₁, (A.card : ℝ) * d₂, mul_pos (Nat.cast_pos.mpr hA_ne.card_pos) hd₂,
    N₀, hN₀_pos, fun r hr ↦ ?_⟩
  have hr_n₁ : (n₁ : ℝ) ≤ r :=
    (Nat.cast_le.mpr ((le_max_left n₁ n₂).trans (le_max_right _ _))).trans hr
  have hr_n₂ : (n₂ : ℝ) ≤ r :=
    (Nat.cast_le.mpr ((le_max_right n₁ n₂).trans (le_max_right _ _))).trans hr
  have hr_r₀Max : r₀Max ≤ r :=
    (Nat.le_ceil r₀Max).trans ((Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_left _ _))).trans hr)
  have hr_r₀ : r₀ ≤ r := (le_max_left _ _).trans hr_r₀Max
  have hr_nn : 0 ≤ r := hr₀_nn.trans hr_r₀
  have h_sub_ball : layerBall r 1 ⊆ closedBall S r := fun g hg ↦ (Finset.mem_filter.mp hg).1
  have h_ball_sub : closedBall S r ⊆ A.biUnion (layerBall r) := by
    intro g hg
    obtain ⟨a, haA, hga⟩ := hA_cover g
    have hga' : (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk g := hga.symm
    rw [QuotientGroup.eq] at hga'
    have hinv : g * a⁻¹ ∈ N := by
      have hc := hN.conj_mem (a⁻¹ * g) hga' a
      simpa [mul_assoc] using hc
    exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_filter.mpr ⟨hg, hinv⟩⟩
  have hlo : d₁ * r ^ abelianRank N ≤ wordGrowthFn S r := by
    calc d₁ * r ^ abelianRank N
        ≤ wordGrowthFn T (c₁ * r) := (hbd₁ r hr_n₁).1
      _ ≤ ((layerBall r 1).card : ℝ) := (hsand1 r hr_r₀).1
      _ ≤ ((closedBall S r).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card h_sub_ball)
      _ = wordGrowthFn S r := (wordGrowthFn_eq_card_closedBall S r).symm
  have hhi : wordGrowthFn S r ≤ (A.card : ℝ) * d₂ * r ^ abelianRank N := by
    have hcard_le : (closedBall S r).card ≤ ∑ a ∈ A, (layerBall r a).card :=
      (Finset.card_le_card h_ball_sub).trans Finset.card_biUnion_le
    have h_each : ∀ a ∈ A, ((layerBall r a).card : ℝ) ≤ wordGrowthFn T (cMax * r) := fun a ha ↦ by
      have hr_a : r₀a a ha ≤ r := by
        have hle := Finset.le_sup' (fun a ↦ if ha : a ∈ A then r₀a a ha else 0) ha
        have hval : (if h : a ∈ A then r₀a a h else 0) = r₀a a ha := by
          split_ifs; rfl
        rw [hval] at hle
        exact hle.trans ((le_max_right _ _).trans hr_r₀Max)
      have hc_a : c₂a a ha ≤ cMax := by
        have hle := Finset.le_sup' (fun a ↦ if ha : a ∈ A then c₂a a ha else 1) ha
        have hval : (if h : a ∈ A then c₂a a h else 1) = c₂a a ha := by
          split_ifs; rfl
        rw [hval] at hle
        exact hle.trans (le_max_right _ _)
      refine (hbd_a a ha r hr_a).trans ?_
      exact monotone_wordGrowthFn T (mul_le_mul_of_nonneg_right hc_a hr_nn)
    calc wordGrowthFn S r
        = ((closedBall S r).card : ℝ) := wordGrowthFn_eq_card_closedBall S r
      _ ≤ ∑ a ∈ A, ((layerBall r a).card : ℝ) := by exact_mod_cast hcard_le
      _ ≤ ∑ _a ∈ A, wordGrowthFn T (cMax * r) := Finset.sum_le_sum h_each
      _ = (A.card : ℝ) * wordGrowthFn T (cMax * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.card : ℝ) * (d₂ * r ^ abelianRank N) :=
          mul_le_mul_of_nonneg_left (hbd₂ r hr_n₂).2 (Nat.cast_nonneg _)
      _ = (A.card : ℝ) * d₂ * r ^ abelianRank N := by ring
  exact ⟨hlo, hhi⟩

/-- For a finitely generated group `G` with a finite-index torsion-free abelian subgroup `N`, `G` is
infinite if and only if `0 < abelianRank N`. -/
theorem infinite_iff_zero_lt_abelianRank {G : Type*} [Group G] [Group.FG G] (N : Subgroup G)
    [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N] :
    Infinite G ↔ 0 < abelianRank N := by
  have hN_fg : Group.FG N := (Group.fg_iff_fg_of_finiteIndex N).mp inferInstance
  let instComm : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  obtain ⟨_, _, ⟨e⟩⟩ := exists_freeAbelianIso_of_finiteIndex N
  have hN_inf_iff : Infinite N ↔ 0 < abelianRank N := by
    rw [e.toEquiv.infinite_iff]
    constructor
    · intro hinf
      by_contra h0
      have hzero : abelianRank N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero] at hinf
      exact not_infinite_iff_finite.mpr inferInstance hinf
    · intro hpos
      let inj : ℤ → (Fin (abelianRank N) → Multiplicative ℤ) :=
        fun m i ↦ if i = ⟨0, hpos⟩ then Multiplicative.ofAdd m else 1
      refine Infinite.of_injective inj fun m₁ m₂ hm ↦ ?_
      have := congrFun hm ⟨0, hpos⟩
      simpa [inj] using this
  have hG_iff_N : Infinite G ↔ Infinite N := by
    have := N.finite_quotient_of_finiteIndex
    constructor
    · intro hinfG
      by_contra hfinN
      rw [not_infinite_iff_finite] at hfinN
      have hfinG : Finite G :=
        Finite.of_equiv ((G ⧸ N) × N) Subgroup.groupEquivQuotientProdSubgroup.symm
      exact not_finite G
    · intro hinfN
      exact Infinite.of_injective N.subtype N.subtype_injective
  exact hG_iff_N.trans hN_inf_iff

/-- Twisted conjugacy growth formula for finitely generated virtually abelian groups: for any
infinite (`0 < abelianRank N`) finitely generated virtually abelian group `G`, normal finite-index
torsion-free abelian subgroup `N`, endomorphism `φ : G →* G` with `N.map φ ≤ N`, and finite
generating set `S` of `G`, the twisted conjugacy growth of `φ` equals
`1 - (minLangEndRank N φ hφ : ℝ) / (abelianRank N : ℝ)`. -/
theorem hasTwistedConjGrowth_virtuallyAbelian {G : Type*} [Group G] [Group.FG G]
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] [IsMulCommutative N] [IsMulTorsionFree N]
    (hrank : 0 < abelianRank N) (φ : G →* G) (hφ : N.map φ ≤ N) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    HasTwistedConjGrowth φ S (1 - (minLangEndRank N φ hφ : ℝ) / (abelianRank N : ℝ)) := by
  have hgrowth := hasTwistedConjGrowth_of_bigTheta φ S hrank
    (twistedConjGrowthFn_virtuallyAbelian_bigTheta N φ hφ hS)
    (wordGrowthFn_virtuallyAbelian_bigTheta N hS)
  have hle : minLangEndRank N φ hφ ≤ abelianRank N := minLangEndRank_le_abelianRank N φ hφ
  have hnat : ((abelianRank N - minLangEndRank N φ hφ : ℕ) : ℝ) / (abelianRank N : ℝ) =
      1 - (minLangEndRank N φ hφ : ℝ) / (abelianRank N : ℝ) := by
    rw [Nat.cast_sub hle, sub_div, div_self (Nat.cast_ne_zero.mpr hrank.ne')]
  rwa [hnat] at hgrowth

end MainTheoremVirtuallyAbelian

end Papers.arxiv_2401_05046

end
