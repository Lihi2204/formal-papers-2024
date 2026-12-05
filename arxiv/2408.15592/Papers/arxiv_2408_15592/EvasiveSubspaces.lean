module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_15592.RankSupport

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

/-!
# Evasive Subspaces and $\mathbb{F}_4/\mathbb{F}_2$ Rank-Metric Witnesses

This module formalizes $(h, r)$-evasive $\mathbb{F}$-subspaces of an $\mathbb{E}$-vector space
$X$ over a finite field extension $\mathbb{E}/\mathbb{F}$ (Definition 2.3 and Lemma 2.3),
together with concrete positive and negative witnesses over $\mathbb{F}_4/\mathbb{F}_2$ for
$1$-minimal rank-metric codes and evasive subspaces:

1. **Definition (`IsEvasive`)**: $J \le_{\mathbb{F}} X$ is $(h, r)$-evasive in $X$ if
   $\langle J \rangle_{\mathbb{E}} = X$ and every $h$-dimensional $\mathbb{E}$-subspace
   $M \le_{\mathbb{E}} X$ satisfies $\dim_{\mathbb{F}}(J \cap M) \le r$.
2. **Dimension monotonicity (`IsEvasive.le_of_le_finrank`, `IsEvasive.sub`)**:
   if $h \le \dim_{\mathbb{E}} X$ and $J$ is $(h, r)$-evasive, then $h \le r$ and $J$ is
   $(h - t, r - t)$-evasive for all $0 \le t \le h$.
3. **Scattered-space upper bound (`IsEvasive.mul_finrank_le`,
   `IsEvasive.finrank_le_div`)**: if $J$ is $(h, h)$-evasive with
   $\dim_{\mathbb{F}} J \ge \dim_{\mathbb{E}} X + 1$, then
   $(h + 1) \dim_{\mathbb{F}} J \le \dim_{\mathbb{E}} X \cdot [\mathbb{E} : \mathbb{F}]$.
4. **Quotient stability (`IsEvasive.map_mkQ`)**: if $U$ is $(b, w)$-evasive in $X$
   and $A \le_{\mathbb{E}} X$ has $\dim_{\mathbb{E}} A \le b$, then $(U + A)/A$ is
   $(b - \dim_{\mathbb{E}} A, w - \dim_{\mathbb{F}}(U \cap A))$-evasive in $X / A$.
5. **Non-vacuity & sharpness witnesses over $\mathbb{F}_4/\mathbb{F}_2$**:
   `RankMetric.isRankMinimalCode_one_gf4_witness`,
   `RankMetric.not_isRankMinimalCode_one_gf4_witness`, and
   `isEvasive_and_not_isEvasive_gf4_witness`.

## Main declarations

* `IsEvasive`, `isEvasive_def`, `isEvasive_iff`.
* `IsEvasive.sub`, `IsEvasive.le_of_le_finrank`,
  `IsEvasive.mul_finrank_le`, `IsEvasive.finrank_le_div`,
  `IsEvasive.map_mkQ`.
* `RankMetric.isRankMinimalCode_one_gf4_witness`,
  `RankMetric.not_isRankMinimalCode_one_gf4_witness`,
  `isEvasive_and_not_isEvasive_gf4_witness`.

## Source correspondence

* `main.tex`:
  * Section 2.2 (lines 235–259): Definition 2.3 and Lemma 2.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15592

/-! ### Evasive subspaces -/


section Evasive

/-- An `F`-subspace `J : Submodule F X` is *`(h, r)`-evasive in `X`* if
`Submodule.span E (J : Set X) = ⊤` and every `h`-dimensional `E`-subspace `M : Submodule E X`
satisfies `(Module.finrank F ↥(J ⊓ M.restrictScalars F) : ℤ) ≤ r`. -/
def IsEvasive (E : Type*) {F X : Type*} [Field F] [Field E] [Algebra F E] [AddCommGroup X]
    [Module F X] [Module E X] [IsScalarTower F E X] (J : Submodule F X) (h : ℕ) (r : ℤ) : Prop :=
  Submodule.span E (J : Set X) = ⊤ ∧
    ∀ M : Submodule E X, Module.finrank E M = h →
      (Module.finrank F ↥(J ⊓ M.restrictScalars F) : ℤ) ≤ r

/-- Definitional expansion of `IsEvasive`. -/
theorem isEvasive_def (E : Type*) {F X : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    (J : Submodule F X) (h : ℕ) (r : ℤ) :
    IsEvasive E J h r =
      (Submodule.span E (J : Set X) = ⊤ ∧
        ∀ M : Submodule E X, Module.finrank E M = h →
          (Module.finrank F ↥(J ⊓ M.restrictScalars F) : ℤ) ≤ r) :=
  rfl

/-- Unfolding characterization of `IsEvasive`. -/
@[simp, grind =]
theorem isEvasive_iff {E F X : Type*} [Field F] [Field E] [Algebra F E] [AddCommGroup X]
    [Module F X] [Module E X] [IsScalarTower F E X] {J : Submodule F X} {h : ℕ} {r : ℤ} :
    IsEvasive E J h r ↔
      Submodule.span E (J : Set X) = ⊤ ∧
        ∀ M : Submodule E X, Module.finrank E M = h →
          (Module.finrank F ↥(J ⊓ M.restrictScalars F) : ℤ) ≤ r :=
  Iff.rfl

private lemma exists_sup_finrank_add_and_inter_ge {E F X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {J : Submodule F X} (hspan : Submodule.span E (J : Set X) = ⊤) :
    ∀ t : ℕ, ∀ N : Submodule E X, Module.finrank E N + t ≤ Module.finrank E X →
      ∃ M : Submodule E X,
        N ≤ M ∧ Module.finrank E M = Module.finrank E N + t ∧
          Module.finrank F ↥(J ⊓ N.restrictScalars F) + t ≤
            Module.finrank F ↥(J ⊓ M.restrictScalars F) := by
  intro t
  induction t with
  | zero =>
    intro N _
    exact ⟨N, le_rfl, rfl, le_rfl⟩
  | succ t ih =>
    intro N hN
    obtain ⟨M₀, hNM₀, hM₀_dim, hM₀_int⟩ := ih N (by omega)
    have hnot_top : M₀ ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hM₀_dim
      omega
    have hnot_sub : ¬ (J : Set X) ⊆ (M₀ : Set X) := fun hsub ↦ by
      have hle : Submodule.span E (J : Set X) ≤ M₀ := Submodule.span_le.mpr hsub
      rw [hspan, top_le_iff] at hle
      exact hnot_top hle
    rw [Set.not_subset] at hnot_sub
    obtain ⟨v, hvJ, hvM₀⟩ := hnot_sub
    let M : Submodule E X := M₀ ⊔ Submodule.span E {v}
    have hv_span_dim : Module.finrank E M = Module.finrank E M₀ + 1 :=
      Submodule.finrank_sup_span_singleton hvM₀
    have hdisj : (J ⊓ M₀.restrictScalars F) ⊓ Submodule.span F {v} = ⊥ := by
      have : FiniteDimensional F X := FiniteDimensional.trans F E X
      rw [eq_bot_iff]
      rintro x ⟨⟨_, hxM₀⟩, hxv⟩
      simp only [SetLike.mem_coe, Submodule.mem_span_singleton] at hxv
      obtain ⟨c, rfl⟩ := hxv
      have hc0 : c = 0 := by
        by_contra hne
        apply hvM₀
        have hc_inv : (algebraMap F E c)⁻¹ • (algebraMap F E c • v) ∈ M₀ := by
          have hcv : algebraMap F E c • v ∈ M₀ := by
            rw [algebraMap_smul]
            exact hxM₀
          exact M₀.smul_mem _ hcv
        rw [← mul_smul, inv_mul_cancel₀ ((map_ne_zero (algebraMap F E)).mpr hne),
          one_smul] at hc_inv
        exact hc_inv
      simp [hc0]
    have hle_int : (J ⊓ M₀.restrictScalars F) ⊔ Submodule.span F {v} ≤
        J ⊓ M.restrictScalars F := by
      refine sup_le (inf_le_inf_left J (Submodule.restrictScalars_mono _ le_sup_left)) ?_
      refine le_inf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvJ)) ?_
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Submodule.restrictScalars_mem]
      exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    have h_int_dim :
        Module.finrank F ↥(J ⊓ M₀.restrictScalars F) + 1 ≤
          Module.finrank F ↥(J ⊓ M.restrictScalars F) := by
      have : FiniteDimensional F X := FiniteDimensional.trans F E X
      have hv0 : v ≠ 0 := fun h0 ↦ hvM₀ (h0 ▸ M₀.zero_mem)
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
        (J ⊓ M₀.restrictScalars F) (Submodule.span F {v})
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hgrass
      have hmono := Submodule.finrank_mono hle_int
      omega
    refine ⟨M, hNM₀.trans le_sup_left, by omega, by omega⟩

/-- If `J` is `(h, r)`-evasive in `X` and `t ≤ h ≤ Module.finrank E X`, then `J` is
`(h - t, r - t)`-evasive in `X`. -/
theorem IsEvasive.sub {E F X : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X] [FiniteDimensional E X]
    {J : Submodule F X} {h : ℕ} {r : ℤ} (hJ : IsEvasive E J h r)
    (hhk : h ≤ Module.finrank E X) {t : ℕ} (hth : t ≤ h) :
    IsEvasive E J (h - t) (r - t) := by
  refine ⟨hJ.1, fun N hN ↦ ?_⟩
  obtain ⟨M, _, hM_dim, hM_int⟩ :=
    exists_sup_finrank_add_and_inter_ge hJ.1 t N (by omega)
  have hM_eq : Module.finrank E M = h := by omega
  have hle := hJ.2 M hM_eq
  omega

/-- If `J` is `(h, r)`-evasive in `X` and `h ≤ Module.finrank E X`, then `(h : ℤ) ≤ r`. -/
theorem IsEvasive.le_of_le_finrank {E F X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {J : Submodule F X} {h : ℕ} {r : ℤ} (hJ : IsEvasive E J h r)
    (hhk : h ≤ Module.finrank E X) :
    (h : ℤ) ≤ r := by
  have h0 := hJ.sub hhk le_rfl
  rw [Nat.sub_self] at h0
  have hbot := h0.2 ⊥ (finrank_bot E X)
  linarith

private lemma evasive_ker_min_rankWeight {E F X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {J : Submodule F X} {h : ℕ} (hJ : IsEvasive E J h h)
    (hhk : h ≤ Module.finrank E X) {n : ℕ} (bJ : Module.Basis (Fin n) F J)
    (G_E : (Fin n → E) →ₗ[E] X)
    (hG_apply : ∀ c : Fin n → E, G_E c = ∑ j : Fin n, c j • (bJ j : X))
    {x : Fin n → E} (hxK : x ∈ LinearMap.ker G_E) (hx0 : x ≠ 0) :
    h + 2 ≤ Module.finrank F (_root_.RankMetric.rowSupport F E x) := by
  have : FiniteDimensional F X := FiniteDimensional.trans F E X
  set m := Module.finrank F E
  set S : Submodule F (Fin n → F) := _root_.RankMetric.rowSupport F E x
  set w := Module.finrank F S
  have hw_pos : 1 ≤ w := by
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hx0 ?_)
    rwa [Submodule.finrank_eq_zero, RankMetric.rowSupport_eq_bot_iff] at h
  let S_E : Submodule E (Fin n → E) :=
    Submodule.span E (RankMetric.embedWord F E n '' (S : Set (Fin n → F)))
  have hx_SE : x ∈ S_E := by
    let τ := Module.finBasis F E
    have hdecomp : x = ∑ i : Fin m,
        τ i • RankMetric.embedWord F E n ((_root_.RankMetric.basisCoordMatrix τ x).row i) := by
      ext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, RankMetric.embedWord_apply, Matrix.row,
        _root_.RankMetric.basisCoordMatrix_apply, smul_eq_mul]
      have hsum := τ.sum_repr (x j)
      simpa [Algebra.smul_def, mul_comm] using hsum.symm
    rw [hdecomp]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨(_root_.RankMetric.basisCoordMatrix τ x).row i, ?_, rfl⟩
    change (_root_.RankMetric.basisCoordMatrix τ x).row i ∈ _root_.RankMetric.rowSupport F E x
    rw [RankMetric.rowSupport_eq_generatedBy_basisCoordMatrix τ x]
    exact Matrix.row_mem_generatedBy _ i
  have hSE_dim : Module.finrank E S_E ≤ w := by
    let bS : Module.Basis (Fin w) F S := Module.finBasis F S
    have hspan_SE : Submodule.span E (Set.range fun i : Fin w ↦
        RankMetric.embedWord F E n (bS i : Fin n → F)) = S_E := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨(bS i : Fin n → F), (bS i).2, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hveq : v = ∑ i : Fin w, bS.repr ⟨v, hv⟩ i • (bS i : Fin n → F) := by
          have h := (congrArg Subtype.val (bS.sum_repr ⟨v, hv⟩)).symm
          simp_rw [Submodule.coe_sum, SetLike.val_smul] at h
          exact h
        rw [hveq, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← hspan_SE]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin w)
  let M : Submodule E X := S_E.map G_E
  have hM_dim : Module.finrank E M ≤ w - 1 := by
    have hrn := (G_E.domRestrict S_E).finrank_range_add_finrank_ker
    have hrange : LinearMap.range (G_E.domRestrict S_E) = M := by
      ext y; simp [M, Submodule.mem_map]
    have hker_pos : 1 ≤ Module.finrank E (LinearMap.ker (G_E.domRestrict S_E)) := by
      refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ ?_)
      rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff] at h
      have hmem : (⟨x, hx_SE⟩ : S_E) ∈ LinearMap.ker (G_E.domRestrict S_E) := hxK
      exact hx0 (congrArg Subtype.val (h ⟨x, hx_SE⟩ hmem))
    rw [hrange] at hrn
    omega
  let φJ : (Fin n → F) →ₗ[F] X := J.subtype.comp bJ.equivFun.symm.toLinearMap
  have hφJ_inj : Function.Injective φJ :=
    J.injective_subtype.comp bJ.equivFun.symm.injective
  have hSJ_le : S.map φJ ≤ J ⊓ M.restrictScalars F := by
    rintro _ ⟨v, hvS, rfl⟩
    refine ⟨(bJ.equivFun.symm v).2, ?_⟩
    change φJ v ∈ M
    refine ⟨RankMetric.embedWord F E n v, Submodule.subset_span ⟨v, hvS, rfl⟩, ?_⟩
    rw [hG_apply]
    simp [φJ, Module.Basis.equivFun_symm_apply]
  have hw_le_int : w ≤ Module.finrank F ↥(J ⊓ M.restrictScalars F) := by
    have h1 : Module.finrank F (S.map φJ) = w :=
      (Submodule.equivMapOfInjective φJ hφJ_inj S).finrank_eq.symm
    exact h1 ▸ Submodule.finrank_mono hSJ_le
  by_contra hbad
  have ha_le : Module.finrank E M ≤ h :=
    (hM_dim.trans (by omega : w - 1 ≤ h)).trans (le_refl h)
  have hJa := hJ.sub hhk (t := h - Module.finrank E M) (Nat.sub_le h _)
  have hsub_eq : h - (h - Module.finrank E M) = Module.finrank E M := Nat.sub_sub_self ha_le
  rw [hsub_eq] at hJa
  have hev := hJa.2 M rfl
  have hev_nat : Module.finrank F ↥(J ⊓ M.restrictScalars F) ≤ Module.finrank E M := by omega
  omega

/-- If `J` is `(h, h)`-evasive in `X` with `h ≤ Module.finrank E X` and
`Module.finrank E X + 1 ≤ Module.finrank F J`, then
`(h + 1) * Module.finrank F J ≤ Module.finrank E X * Module.finrank F E`. -/
theorem IsEvasive.mul_finrank_le {E F X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {J : Submodule F X} {h : ℕ} (hJ : IsEvasive E J h h)
    (hhk : h ≤ Module.finrank E X) (hJbig : Module.finrank E X + 1 ≤ Module.finrank F J) :
    (h + 1) * Module.finrank F J ≤ Module.finrank E X * Module.finrank F E := by
  have : FiniteDimensional F X := FiniteDimensional.trans F E X
  set k := Module.finrank E X
  set m := Module.finrank F E
  set n := Module.finrank F J
  have hJbig' : k + 1 ≤ n := hJbig
  let bJ : Module.Basis (Fin n) F J := Module.finBasis F J
  let G_E : (Fin n → E) →ₗ[E] X :=
    LinearMap.lsum E (fun _ : Fin n ↦ E) E fun j ↦ LinearMap.toSpanSingleton E X (bJ j : X)
  have hG_apply : ∀ c : Fin n → E, G_E c = ∑ j : Fin n, c j • (bJ j : X) := fun c ↦ by
    simp [G_E]
  have hG_surj : Function.Surjective G_E := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hJ.1, Submodule.span_le]
    intro x hx
    refine ⟨fun j ↦ algebraMap F E (bJ.repr ⟨x, hx⟩ j), ?_⟩
    rw [hG_apply]
    have hval := congrArg Subtype.val (bJ.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at hval
    simpa only [SetLike.val_smul, algebraMap_smul] using hval
  let K : Submodule E (Fin n → E) := LinearMap.ker G_E
  have hK_dim : Module.finrank E K = n - k := by
    have hrn := G_E.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hG_surj, finrank_top, Module.finrank_fin_fun E] at hrn
    change k + Module.finrank E K = n at hrn
    omega
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hK_dim
    omega
  rw [ne_eq, eq_bot_iff] at hK_ne
  obtain ⟨x₀, hx₀K, hx₀ne⟩ := IsConcreteLE.not_le_iff_exists.mp hK_ne
  have hm_ge : h + 2 ≤ m :=
    (evasive_ker_min_rankWeight hJ hhk bJ G_E hG_apply hx₀K hx₀ne).trans
      (RankMetric.finrank_rowSupport_le_finrank x₀)
  obtain ⟨W, _, hW_dim⟩ := Submodule.exists_le_and_finrank_eq (a := (⊤ : Submodule F E))
    (h := h + 1) (by rw [finrank_top]; exact (by omega : h + 1 ≤ m))
  let Wn : Submodule F (Fin n → E) := Submodule.pi Set.univ fun _ ↦ W
  have hWn_dim : Module.finrank F Wn = n * (h + 1) := by
    let eW : Wn ≃ₗ[F] (Fin n → W) :=
      { toFun := fun x j ↦ ⟨x.1 j, x.2 j trivial⟩
        invFun := fun y ↦ ⟨fun j ↦ (y j).1, fun j _ ↦ (y j).2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [eW.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      hW_dim]
  have hK_F_dim : Module.finrank F ↥(K.restrictScalars F) = m * (n - k) := by
    have h1 : Module.finrank F ↥(K.restrictScalars F) = Module.finrank F ↥K := rfl
    rw [h1, ← Module.finrank_mul_finrank F E K, hK_dim]
  have hambient_dim : Module.finrank F (Fin n → E) = n * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  by_contra hgt
  push Not at hgt
  have hsum_gt : Module.finrank F (Fin n → E) <
      Module.finrank F (K.restrictScalars F) + Module.finrank F Wn := by
    rw [hambient_dim, hK_F_dim, hWn_dim]
    have hkn : k ≤ n := by omega
    zify [hkn]
    nlinarith
  have hinf_ne : K.restrictScalars F ⊓ Wn ≠ ⊥ := by
    intro hbot
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (K.restrictScalars F) Wn
    rw [hbot, finrank_bot, add_zero] at hgrass
    have hle := Submodule.finrank_le (K.restrictScalars F ⊔ Wn)
    omega
  rw [ne_eq, eq_bot_iff] at hinf_ne
  obtain ⟨x, ⟨hxK, hxWn⟩, hx0⟩ := IsConcreteLE.not_le_iff_exists.mp hinf_ne
  have hx_wt_le : Module.finrank F (_root_.RankMetric.rowSupport F E x) ≤ h + 1 := by
    let res : (E →ₗ[F] F) →ₗ[F] (W →ₗ[F] F) := LinearMap.lcomp F F W.subtype
    let evW : (W →ₗ[F] F) →ₗ[F] (Fin n → F) :=
      LinearMap.pi fun j : Fin n ↦
        (LinearMap.applyₗ (⟨x j, hxWn j trivial⟩ : W) : (W →ₗ[F] F) →ₗ[F] F)
    have hle_range : _root_.RankMetric.rowSupport F E x ≤ LinearMap.range evW := by
      rintro v hv
      obtain ⟨f, hf⟩ := (_root_.RankMetric.mem_rowSupport_iff F E x v).mp hv
      exact ⟨res f, by ext j; simpa [evW, res] using hf j⟩
    have hdim_dualW : Module.finrank F (W →ₗ[F] F) = h + 1 :=
      (Subspace.dual_finrank_eq (K := F) (V := W)).trans hW_dim
    exact (Submodule.finrank_mono hle_range).trans
      ((LinearMap.finrank_range_le evW).trans_eq hdim_dualW)
  have hx_wt_ge := evasive_ker_min_rankWeight hJ hhk bJ G_E hG_apply hxK hx0
  omega

/-- Real division form of `IsEvasive.mul_finrank_le`: under `IsEvasive E J h h`,
`h ≤ Module.finrank E X`, and `Module.finrank E X + 1 ≤ Module.finrank F J`, we have
`(Module.finrank F J : ℝ) ≤ (Module.finrank E X * Module.finrank F E : ℝ) / (h + 1)`. -/
theorem IsEvasive.finrank_le_div {E F X : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X]
    [FiniteDimensional E X] {J : Submodule F X} {h : ℕ} (hJ : IsEvasive E J h h)
    (hhk : h ≤ Module.finrank E X) (hJbig : Module.finrank E X + 1 ≤ Module.finrank F J) :
    (Module.finrank F J : ℝ) ≤
      (Module.finrank E X * Module.finrank F E : ℝ) / (h + 1 : ℝ) := by
  have hnat := hJ.mul_finrank_le hhk hJbig
  have hreal : ((h + 1 : ℕ) : ℝ) * (Module.finrank F J : ℝ) ≤
      (Module.finrank E X : ℝ) * (Module.finrank F E : ℝ) := by
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (h + 1 : ℝ) := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  simpa [Nat.cast_add, Nat.cast_one] using hreal

/-- If `U : Submodule F X` is `(b, w)`-evasive in `X` and `A : Submodule E X` satisfies
`Module.finrank E A ≤ b`, then `U.map (A.mkQ.restrictScalars F)` is
`(b - Module.finrank E A, w - Module.finrank F ↥(U ⊓ A.restrictScalars F))`-evasive in
`X ⧸ A`. -/
theorem IsEvasive.map_mkQ {E F X : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [AddCommGroup X] [Module F X] [Module E X] [IsScalarTower F E X] [FiniteDimensional E X]
    {U : Submodule F X} {b : ℕ} {w : ℤ} (hU : IsEvasive E U b w) (A : Submodule E X)
    (ha : Module.finrank E A ≤ b) :
    IsEvasive E (U.map (A.mkQ.restrictScalars F)) (b - Module.finrank E A)
      (w - Module.finrank F ↥(U ⊓ A.restrictScalars F)) := by
  have : FiniteDimensional F X := FiniteDimensional.trans F E X
  refine ⟨?_, fun T hT ↦ ?_⟩
  · have hmk : ∀ x ∈ Submodule.span E (U : Set X),
        A.mkQ x ∈ Submodule.span E
          ((U.map (A.mkQ.restrictScalars F) : Submodule F (X ⧸ A)) : Set (X ⧸ A)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span ⟨u, hu, rfl⟩
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        simpa only [map_add] using Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        simpa only [map_smul] using Submodule.smul_mem _ c hx
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := A.mkQ_surjective q
    exact hmk x (hU.1.symm ▸ Submodule.mem_top)
  · let W : Submodule E X := T.comap A.mkQ
    have hAW : A ≤ W := fun x hx ↦ by
      change A.mkQ x ∈ T
      rw [A.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr hx]
      exact T.zero_mem
    have hW_map : W.map A.mkQ = T := by
      rw [Submodule.map_comap_eq, A.range_mkQ, top_inf_eq]
    have hW_dim : Module.finrank E W = b := by
      have hrn := (A.mkQ.domRestrict W).finrank_range_add_finrank_ker
      have hrange : LinearMap.range (A.mkQ.domRestrict W) = T := by
        ext q
        simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
        constructor
        · rintro ⟨x, hxW, rfl⟩; exact hxW
        · intro hqT
          obtain ⟨x, rfl⟩ := A.mkQ_surjective q
          exact ⟨x, hqT, rfl⟩
      let e : LinearMap.ker (A.mkQ.domRestrict W) ≃ₗ[E] A :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hx := x.2
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, A.mkQ_apply,
              Submodule.Quotient.mk_eq_zero] at hx
            exact hx⟩
          invFun := fun x ↦ ⟨⟨x.1, hAW x.2⟩, by
            change A.mkQ x.1 = 0
            rw [A.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr x.2]⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [hrange, e.finrank_eq, hT] at hrn
      omega
    have hUW_le := hU.2 W hW_dim
    have hinter :
        (U.map (A.mkQ.restrictScalars F)) ⊓ T.restrictScalars F =
          (U ⊓ W.restrictScalars F).map (A.mkQ.restrictScalars F) := by
      ext q
      simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨⟨u, huU, rfl⟩, hqT⟩
        exact ⟨u, ⟨huU, hqT⟩, rfl⟩
      · rintro ⟨u, ⟨huU, huW⟩, rfl⟩
        exact ⟨⟨u, huU, rfl⟩, huW⟩
    rw [hinter]
    let φ : (U ⊓ W.restrictScalars F : Submodule F X) →ₗ[F] X ⧸ A :=
      (A.mkQ.restrictScalars F).domRestrict (U ⊓ W.restrictScalars F)
    have hrange_φ : LinearMap.range φ =
        (U ⊓ W.restrictScalars F).map (A.mkQ.restrictScalars F) := by
      ext q; simp [φ, Submodule.mem_map]
    let eker : LinearMap.ker φ ≃ₗ[F] (U ⊓ A.restrictScalars F : Submodule F X) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, by
          have hx := x.2
          rw [LinearMap.mem_ker] at hx
          change A.mkQ x.1.1 = 0 at hx
          rw [A.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
          exact hx⟩
        invFun := fun x ↦ ⟨⟨x.1, x.2.1, hAW x.2.2⟩, by
          change A.mkQ x.1 = 0
          rw [A.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr x.2.2]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange_φ, eker.finrank_eq] at hrn
    omega

end Evasive


/-! ### Non-vacuity and sharpness witnesses over $\mathbb{F}_4 / \mathbb{F}_2$ -/

section GF4Witnesses

open Polynomial

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma irreducible_X_sq_add_X_add_one_zmod_two :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; simp) ?_
  intro x hx
  rcases zmod_two_eq_zero_or_one x with rfl | rfl
  · simp [IsRoot] at hx
  · rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hx
    exact absurd hx (by decide)

private abbrev GF4 : Type := AdjoinRoot (X ^ 2 + X + 1 : (ZMod 2)[X])

private local instance gf4_fact : Fact (Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X])) :=
  ⟨irreducible_X_sq_add_X_add_one_zmod_two⟩

private lemma gf4_monic : (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic := by
  have h : (X ^ 2 + X + 1 : (ZMod 2)[X]) = X ^ 2 + (X + 1) := by ring
  rw [h]
  exact Polynomial.monic_X_pow_add (by compute_degree!)

private lemma gf4_eval_root :
    let ω : GF4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
    ω ^ 2 + ω + 1 = 0 := by
  intro ω
  have h := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : (ZMod 2)[X])
  simpa [ω, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h

private lemma gf4_finrank : Module.finrank (ZMod 2) GF4 = 2 := by
  rw [(AdjoinRoot.powerBasis' gf4_monic).finrank]
  dsimp [AdjoinRoot.powerBasis']
  compute_degree!

private lemma gf4_li :
    LinearIndependent (ZMod 2) (![(1 : GF4), AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])]) := by
  let ω : GF4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  have hω_not_mem : ω ∉ (Submodule.span (ZMod 2) {(1 : GF4)} : Submodule (ZMod 2) GF4) := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hroot : ω ^ 2 + ω + 1 = 0 := gf4_eval_root
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc
      rw [← hc] at hroot
      simp at hroot
    · rw [one_smul] at hc
      have h2 : (1 : GF4) + 1 = 0 := by
        simpa using congrArg (algebraMap (ZMod 2) GF4) (by decide : (1 + 1 : ZMod 2) = 0)
      rw [← hc, one_pow, h2, zero_add] at hroot
      exact one_ne_zero hroot
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • (1 : GF4) + c 1 • ω = 0 := by simpa [Fin.sum_univ_two] using hc
  have hc1 : c 1 = 0 := by
    rcases zmod_two_eq_zero_or_one (c 1) with h1 | h1
    · exact h1
    · exfalso
      apply hω_not_mem
      rw [h1, one_smul] at hsum
      have h1eq : ω = -(c 0 • (1 : GF4)) := eq_neg_of_add_eq_zero_right hsum
      rw [h1eq]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  rw [hc1, zero_smul, add_zero] at hsum
  have hc0 : c 0 = 0 := by
    rcases zmod_two_eq_zero_or_one (c 0) with h0 | h0
    · exact h0
    · rw [h0, one_smul] at hsum
      exact absurd hsum one_ne_zero
  fin_cases i <;> assumption

private lemma gf4_span :
    ⊤ ≤ Submodule.span (ZMod 2)
      (Set.range (![(1 : GF4), AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])])) := by
  have : FiniteDimensional (ZMod 2) GF4 :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' gf4_monic).basis
  refine (Submodule.eq_top_of_finrank_eq ?_).ge
  rw [finrank_span_eq_card gf4_li, Fintype.card_fin, gf4_finrank]

private noncomputable def gf4Basis : Module.Basis (Fin 2) (ZMod 2) GF4 :=
  Module.Basis.mk gf4_li gf4_span

/-- Positive witness over $\mathbb{F}_4/\mathbb{F}_2$: there exists a degree-$2$ extension `E` of
`ZMod 2` and a `1`-dimensional code `C : Submodule E (Fin 2 → E)` that is `1`-minimal and achieves
`rankWeight (ZMod 2) C = Module.finrank (ZMod 2) C`. -/
theorem RankMetric.isRankMinimalCode_one_gf4_witness :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : FiniteDimensional (ZMod 2) E)
      (C : Submodule E (Fin 2 → E)),
      Module.finrank (ZMod 2) E = 2 ∧ Module.finrank E C = 1 ∧
        RankMetric.IsRankMinimalCode (ZMod 2) C 1 ∧
        RankMetric.rankWeight (ZMod 2) (C : Set (Fin 2 → E)) = Module.finrank (ZMod 2) C := by
  have hfin : FiniteDimensional (ZMod 2) GF4 :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' gf4_monic).basis
  let b : Module.Basis (Fin 2) (ZMod 2) GF4 := gf4Basis
  have hdimE : Module.finrank (ZMod 2) GF4 = 2 := gf4_finrank
  let ω : GF4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  let C : Submodule GF4 (Fin 2 → GF4) := Submodule.span GF4 {![1, ω]}
  have hv0 : (![1, ω] : Fin 2 → GF4) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp at h0
  have hCdim : Module.finrank GF4 C = 1 := finrank_span_singleton hv0
  refine ⟨GF4, inferInstance, inferInstance, hfin, C, hdimE, hCdim, ?_, ?_⟩
  · rw [RankMetric.isRankMinimalCode_one]
    intro α β hα hα0 hβ hβ0 _
    rw [Submodule.mem_span_singleton] at hα hβ
    obtain ⟨a, rfl⟩ := hα
    obtain ⟨b', rfl⟩ := hβ
    have ha0 : a ≠ 0 := fun h ↦ hα0 (by simp [h])
    have hb0 : b' ≠ 0 := fun h ↦ hβ0 (by simp [h])
    rw [RankMetric.rowSupport_smul hb0, RankMetric.rowSupport_smul ha0]
  · let G : Matrix (Fin 1) (Fin 2) GF4 := Matrix.of fun _ ↦ ![1, ω]
    have hG : TauCeti.LinearCode.IsGeneratorMatrix C G := by
      rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
      congr 1
      ext x
      constructor
      · rintro ⟨i, rfl⟩; rfl
      · rintro rfl; exact ⟨0, rfl⟩
    rw [RankMetric.rankWeight_eq_finrank_iff_span_cols_eq_top hCdim hG, eq_top_iff]
    intro x _
    have hsum := b.sum_repr (x 0)
    have hb0 : b 0 = 1 := by simp [b, gf4Basis]
    have hb1 : b 1 = ω := by simp [b, gf4Basis, ω]
    have hxeq : x = b.repr (x 0) 0 • G.col 0 + b.repr (x 0) 1 • G.col 1 := by
      ext i
      fin_cases i
      have h0 : G.col 0 0 = 1 := rfl
      have h1 : G.col 1 0 = ω := rfl
      rw [Fin.sum_univ_two, hb0, hb1] at hsum
      simp only [Pi.add_apply, Pi.smul_apply]
      exact hsum.symm
    rw [hxeq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Negative witness over $\mathbb{F}_4/\mathbb{F}_2$: for the degree-$2$ extension `E` of `ZMod 2`,
the full code `⊤ : Submodule E (Fin 2 → E)` is not `1`-minimal. -/
theorem RankMetric.not_isRankMinimalCode_one_gf4_witness :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : FiniteDimensional (ZMod 2) E),
      ¬ RankMetric.IsRankMinimalCode (ZMod 2) (⊤ : Submodule E (Fin 2 → E)) 1 := by
  have hfin : FiniteDimensional (ZMod 2) GF4 :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' gf4_monic).basis
  let b : Module.Basis (Fin 2) (ZMod 2) GF4 := gf4Basis
  let ω : GF4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  refine ⟨GF4, inferInstance, inferInstance, hfin, ?_⟩
  intro hmin
  rw [RankMetric.isRankMinimalCode_one] at hmin
  let α : Fin 2 → GF4 := ![1, ω]
  let β : Fin 2 → GF4 := ![1, 0]
  have hα0 : α ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [α] at h0
  have hβ0 : β ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [β] at h0
  have hb0 : b 0 = 1 := by simp [b, gf4Basis]
  have hb1 : b 1 = ω := by simp [b, gf4Basis, ω]
  have hrep0 : b.repr 1 = Finsupp.single 0 1 := by rw [← hb0, b.repr_self]
  have hrep1 : b.repr ω = Finsupp.single 1 1 := by rw [← hb1, b.repr_self]
  have hle : _root_.RankMetric.rowSupport (ZMod 2) GF4 β ≤
      _root_.RankMetric.rowSupport (ZMod 2) GF4 α := by
    rintro v hv
    obtain ⟨f, hf⟩ := (_root_.RankMetric.mem_rowSupport_iff (ZMod 2) GF4 β v).mp hv
    let g : GF4 →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) ![f 1, 0]
    refine (_root_.RankMetric.mem_rowSupport_iff (ZMod 2) GF4 α v).mpr ⟨g, fun i ↦ ?_⟩
    fin_cases i
    · simpa [g, α, β, hrep0] using hf 0
    · simpa [g, α, β, hrep1] using hf 1
  have heq := hmin Submodule.mem_top hα0 Submodule.mem_top hβ0 hle
  have hmem : (![0, 1] : Fin 2 → ZMod 2) ∈ _root_.RankMetric.rowSupport (ZMod 2) GF4 α := by
    refine (_root_.RankMetric.mem_rowSupport_iff (ZMod 2) GF4 α _).mpr
      ⟨b.constr (ZMod 2) ![0, 1], fun i ↦ ?_⟩
    fin_cases i <;> simp [α, hrep0, hrep1]
  rw [← heq, _root_.RankMetric.mem_rowSupport_iff] at hmem
  obtain ⟨f, hf⟩ := hmem
  have h1 := hf 1
  simp [β] at h1

/-- Positive and negative witnesses for evasive subspaces over $\mathbb{F}_4/\mathbb{F}_2$:
in `Fin 2 → E`, `span_{ZMod 2} {![1, 0], ![0, ω]}` is `(1, 1)`-evasive, while in `Fin 1 → E`,
`⊤` is not `(1, 1)`-evasive. -/
theorem isEvasive_and_not_isEvasive_gf4_witness :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : FiniteDimensional (ZMod 2) E)
      (J : Submodule (ZMod 2) (Fin 2 → E)),
      IsEvasive E J 1 1 ∧
        ¬ IsEvasive E (⊤ : Submodule (ZMod 2) (Fin 1 → E)) 1 1 := by
  have hfin : FiniteDimensional (ZMod 2) GF4 :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis' gf4_monic).basis
  let b : Module.Basis (Fin 2) (ZMod 2) GF4 := gf4Basis
  let ω : GF4 := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod 2)[X])
  let J : Submodule (ZMod 2) (Fin 2 → GF4) := Submodule.span (ZMod 2) {![1, 0], ![0, ω]}
  have hω0 : ω ≠ 0 := by
    intro h0
    have hroot : ω ^ 2 + ω + 1 = 0 := gf4_eval_root
    rw [h0] at hroot
    simp at hroot
  have hdimE : Module.finrank (ZMod 2) GF4 = 2 := gf4_finrank
  refine ⟨GF4, inferInstance, inferInstance, hfin, J, ⟨?_, fun M hM ↦ ?_⟩, ?_⟩
  · refine eq_top_iff.mpr fun x _ ↦ ?_
    have h0 : (![(1 : GF4), 0] : Fin 2 → GF4) ∈ J := Submodule.subset_span (by simp)
    have h1 : (![(0 : GF4), ω] : Fin 2 → GF4) ∈ J := Submodule.subset_span (by simp)
    have hx_eq : x = x 0 • ![(1 : GF4), 0] + (x 1 * ω⁻¹) • ![(0 : GF4), ω] := by
      ext i; fin_cases i <;> simp [hω0]
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1))
  · have hpair : ∀ x y : Fin 2 → GF4, x ∈ J ⊓ M.restrictScalars (ZMod 2) →
        y ∈ J ⊓ M.restrictScalars (ZMod 2) → x ≠ 0 → y ≠ 0 → x = y := by
      intro x y ⟨hxJ, hxM⟩ ⟨hyJ, hyM⟩ hx0 hy0
      have hx_form : ∃ a₁ b₁ : ZMod 2,
          x = ![algebraMap (ZMod 2) GF4 a₁, algebraMap (ZMod 2) GF4 b₁ * ω] := by
        change x ∈ Submodule.span (ZMod 2) (insert ![(1 : GF4), 0] {![0, ω]}) at hxJ
        rw [Submodule.mem_span_insert] at hxJ
        obtain ⟨a₁, z, hz, hx_eq⟩ := hxJ
        rw [Submodule.mem_span_singleton] at hz
        obtain ⟨b₁, hz_eq⟩ := hz
        refine ⟨a₁, b₁, ?_⟩
        rw [hx_eq, ← hz_eq]
        ext i; fin_cases i <;> simp [Algebra.smul_def]
      have hy_form : ∃ a₂ b₂ : ZMod 2,
          y = ![algebraMap (ZMod 2) GF4 a₂, algebraMap (ZMod 2) GF4 b₂ * ω] := by
        change y ∈ Submodule.span (ZMod 2) (insert ![(1 : GF4), 0] {![0, ω]}) at hyJ
        rw [Submodule.mem_span_insert] at hyJ
        obtain ⟨a₂, z, hz, hy_eq⟩ := hyJ
        rw [Submodule.mem_span_singleton] at hz
        obtain ⟨b₂, hz_eq⟩ := hz
        refine ⟨a₂, b₂, ?_⟩
        rw [hy_eq, ← hz_eq]
        ext i; fin_cases i <;> simp [Algebra.smul_def]
      obtain ⟨a₁, b₁, hx_eq⟩ := hx_form
      obtain ⟨a₂, b₂, hy_eq⟩ := hy_form
      obtain ⟨v, _, hvspan⟩ := finrank_eq_one_iff'.mp hM
      obtain ⟨cx, hcx⟩ := hvspan ⟨_, hxM⟩
      obtain ⟨cy, hcy⟩ := hvspan ⟨_, hyM⟩
      have hcx0 : cx ≠ 0 := fun hc ↦ hx0 (by
        have := congrArg Subtype.val hcx
        rw [hc, zero_smul] at this
        exact this.symm)
      have hy_smul : y = (cy * cx⁻¹) • x := by
        have hvx : (cx • v : Fin 2 → GF4) = x := congrArg Subtype.val hcx
        have hvy : (cy • v : Fin 2 → GF4) = y := congrArg Subtype.val hcy
        rw [← hvy, ← hvx, smul_smul, inv_mul_cancel_right₀ hcx0]
      rcases eq_or_ne (x 0) 0 with hx_z | hx_nz
      · have hy0_eq : y 0 = 0 := by rw [hy_smul]; simp [hx_z]
        have ha1 : a₁ = 0 := by
          have h0 := congrFun hx_eq 0
          rw [hx_z] at h0
          exact (algebraMap (ZMod 2) GF4).injective (by simpa using h0.symm)
        have ha2 : a₂ = 0 := by
          have h0 := congrFun hy_eq 0
          rw [hy0_eq] at h0
          exact (algebraMap (ZMod 2) GF4).injective (by simpa using h0.symm)
        have hb1 : b₁ = 1 := by
          rcases zmod_two_eq_zero_or_one b₁ with rfl | rfl
          · exfalso; apply hx0; rw [hx_eq, ha1]; simp
          · rfl
        have hb2 : b₂ = 1 := by
          rcases zmod_two_eq_zero_or_one b₂ with rfl | rfl
          · exfalso; apply hy0; rw [hy_eq, ha2]; simp
          · rfl
        rw [hx_eq, hy_eq, ha1, ha2, hb1, hb2]
      · have ha1 : a₁ = 1 := by
          rcases zmod_two_eq_zero_or_one a₁ with h0 | h1
          · exfalso; apply hx_nz; rw [hx_eq, h0]; simp
          · exact h1
        have hc_eq : cy * cx⁻¹ = algebraMap (ZMod 2) GF4 a₂ := by
          have h0 := congrFun hy_smul 0
          have hx0_val : x 0 = 1 := by rw [hx_eq, ha1]; simp
          have hy0_val : y 0 = algebraMap (ZMod 2) GF4 a₂ := by rw [hy_eq]; simp
          rw [Pi.smul_apply, smul_eq_mul, hx0_val, hy0_val, mul_one] at h0
          exact h0.symm
        have ha2 : a₂ = 1 := by
          rcases zmod_two_eq_zero_or_one a₂ with h0 | h1
          · exfalso; apply hy0; rw [hy_smul, hc_eq, h0]; simp
          · exact h1
        rw [hy_smul, hc_eq, ha2, map_one, one_smul]
    by_cases hbot : J ⊓ M.restrictScalars (ZMod 2) = ⊥
    · rw [hbot, finrank_bot]
      simp
    · rw [eq_bot_iff] at hbot
      obtain ⟨x₀, hx₀mem, hx₀ne⟩ := IsConcreteLE.not_le_iff_exists.mp hbot
      have hle_span : J ⊓ M.restrictScalars (ZMod 2) ≤ Submodule.span (ZMod 2) {x₀} := by
        intro y hy
        by_cases hy0 : y = 0
        · simp [hy0]
        · rw [hpair y x₀ hy hx₀mem hy0 hx₀ne]
          exact Submodule.subset_span rfl
      have hdim_le : Module.finrank (ZMod 2) ↥(J ⊓ M.restrictScalars (ZMod 2)) ≤ 1 :=
        (Submodule.finrank_mono hle_span).trans (finrank_span_singleton hx₀ne).le
      exact_mod_cast hdim_le
  · intro h
    have hev := h.2 (⊤ : Submodule GF4 (Fin 1 → GF4))
      (by rw [finrank_top, Module.finrank_fin_fun])
    rw [Submodule.restrictScalars_top, inf_top_eq, finrank_top,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      hdimE, one_mul] at hev
    omega

end GF4Witnesses

end Papers.arxiv_2408_15592
