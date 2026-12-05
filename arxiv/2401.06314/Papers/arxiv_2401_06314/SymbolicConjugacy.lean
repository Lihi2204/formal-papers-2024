module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aihua Fan, Shilei Fan, Yahia Mwanis, Yuefei
   Wang, "$p$-adic rational maps having empty Fatou set", arXiv:2401.06314,
   https://arxiv.org/abs/2401.06314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Papers.arxiv_2401_06314.TargetRationalMap

import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Symbolic Shift Conjugacy on the Ring of Integers

This module determines the symbolic dynamics of the restricted rational self-map
$\phi|_{\mathcal{O}_K}$ (`restrictedRatMap`) over any finite algebraic extension
$K / \mathbb{Q}_p$. Equipping the finite residue field $\kappa_K$ (`𝓀[K]`) with the discrete
topology (`residueFieldDiscreteTopologicalSpace`), the coding map
$H : \mathcal{O}_K \to \kappa_K^{\mathbb{N}}$ defined by $H(z)_i = \overline{\phi^i(z)}$
(`symbolicCodingMap`) is continuous, injective (via iterated local scaling on residue balls), and
surjective (via finite-quotient bijectivity modulo $\mathfrak{m}_K^k$ and compactness of
$\mathcal{O}_K$). It therefore upgrades to a homeomorphism `symbolicConjugacy` giving a
topological conjugacy between $(\mathcal{O}_K, \phi)$ and the one-sided full shift
$(\kappa_K^{\mathbb{N}}, \sigma)$ (`Dynamics.oneSidedShift`).

## Main declarations

- `Papers.arxiv_2401_06314.residueFieldDiscreteTopologicalSpace`: discrete topology on $\kappa_K$.
- `Papers.arxiv_2401_06314.symbolicCodingMap`,
  `Papers.arxiv_2401_06314.semiconj_symbolicCodingMap`,
  `Papers.arxiv_2401_06314.continuous_symbolicCodingMap`,
  `Papers.arxiv_2401_06314.injective_symbolicCodingMap`,
  `Papers.arxiv_2401_06314.surjective_restrictedRatMap_on_residue_ball`,
  `Papers.arxiv_2401_06314.surjective_symbolicCodingMap`,
  `Papers.arxiv_2401_06314.isTopologicalSemiconj_symbolicCodingMap`: itinerary map $H$ and its
  continuity, injectivity, local coset surjectivity, and topological semiconjugacy properties.
- `Papers.arxiv_2401_06314.symbolicConjugacy`,
  `Papers.arxiv_2401_06314.isTopologicalConjugacy_symbolicConjugacy`,
  `Papers.arxiv_2401_06314.isTopologicallyConjugate_restrictedRatMap_oneSidedShift`: homeomorphic
  topological conjugacy $(\mathcal{O}_K, \phi) \simeq_t (\kappa_K^{\mathbb{N}}, \sigma)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.06314`), Section 3
(`\label{finite-extension-version}`, proof of Theorem 1.1 at `main.tex:312-322`):
- Shift space $\Sigma_{\mathbb{F}_{p^f}} = (\mathbb{F}_{p^f})^{\mathbb{N}}$ with discrete residue
  alphabet (`main.tex:313-317`): `residueFieldDiscreteTopologicalSpace`, `Dynamics.oneSidedShift`.
- Coding map $H(z)_i = \overline{\phi^i(z)}$ and shift intertwining $\sigma \circ H = H \circ \phi$
  (`main.tex:318-321`, where `main.tex:321` writes the transposed notation $\sigma \circ H =
  \phi \circ H$): `symbolicCodingMap`, `semiconj_symbolicCodingMap`,
  `continuous_symbolicCodingMap`, `injective_symbolicCodingMap`,
  `surjective_restrictedRatMap_on_residue_ball`, `surjective_symbolicCodingMap`,
  `isTopologicalSemiconj_symbolicCodingMap`.
- Topological conjugacy $(\mathcal{O}_K, \phi) \simeq_t (\Sigma_{\mathbb{F}_{p^f}}, \sigma)$
  (`main.tex:316-322`, adapting Woodcock–Smart `\cite[Theorem 1]{WS98}`): `symbolicConjugacy`,
  `isTopologicalConjugacy_symbolicConjugacy`,
  `isTopologicallyConjugate_restrictedRatMap_oneSidedShift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_06314

open Filter Function IsLocalRing IsNonarchimedeanLocalField Set Topology ValuativeRel

section SymbolicDynamicsOnIntegerRing

/-- Discrete topology on the finite residue field $\kappa_K$, kept as a named definition and used
locally or via `let` binders so no global topology instance is registered on
`IsLocalRing.ResidueField`. -/
@[instance_reducible]
def residueFieldDiscreteTopologicalSpace (K : Type*) [Field K] [ValuativeRel K] :
    TopologicalSpace 𝓀[K] := ⊥

attribute [local instance] residueFieldDiscreteTopologicalSpace

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [TauCeti.FinitePadicExtension K p]

private local instance instDiscreteTopologyResidueField : DiscreteTopology 𝓀[K] := ⟨rfl⟩

private lemma isClosed_maximalIdeal_pow (r : ℕ) :
    IsClosed ((𝓂[K] ^ r : Ideal ↥𝒪[K]) : Set ↥𝒪[K]) :=
  AddSubgroup.isClosed_of_isOpen (𝓂[K] ^ r).toAddSubgroup
    (IsLocalRing.isOpen_maximalIdeal_pow (R := ↥𝒪[K]) r)

private lemma continuous_residue_integerRing :
    Continuous (residue 𝒪[K] : ↥𝒪[K] → 𝓀[K]) := by
  rw [continuous_discrete_rng]
  intro a
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  change IsOpen ((residue 𝒪[K]) ⁻¹' {residue 𝒪[K] x₀})
  have hpre : (residue 𝒪[K]) ⁻¹' {residue 𝒪[K] x₀} =
      (fun x : ↥𝒪[K] ↦ x - x₀) ⁻¹' ((𝓂[K] : Ideal ↥𝒪[K]) : Set ↥𝒪[K]) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, SetLike.mem_coe]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  rw [hpre]
  exact (IsLocalRing.isOpen_maximalIdeal (R := ↥𝒪[K])).preimage
    (continuous_id.sub continuous_const)

variable (p) in
/-- Symbolic coding map $H : \mathcal{O}_K \to \kappa_K^{\mathbb{N}}$ sending $z \in \mathcal{O}_K$
to the residue itinerary $i \mapsto \overline{\phi^i(z)}$ under `restrictedRatMap`. -/
noncomputable def symbolicCodingMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (z : 𝒪[K]) (i : ℕ) : 𝓀[K] :=
  residue 𝒪[K] ((restrictedRatMap p hn hmn hπ)^[i] z)

/-- Coordinate evaluation of `symbolicCodingMap`. -/
@[simp]
lemma symbolicCodingMap_apply {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (z : 𝒪[K]) (i : ℕ) :
    symbolicCodingMap p hn hmn hπ z i =
      residue 𝒪[K] ((restrictedRatMap p hn hmn hπ)^[i] z) := rfl

/-- `symbolicCodingMap` intertwines `restrictedRatMap` with `Dynamics.oneSidedShift`:
$H(\phi(z)) = \sigma(H(z))$ for all $z \in \mathcal{O}_K$. -/
theorem semiconj_symbolicCodingMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    Function.Semiconj (symbolicCodingMap p hn hmn hπ)
      (restrictedRatMap p hn hmn hπ) Dynamics.oneSidedShift := by
  intro z
  funext i
  rw [symbolicCodingMap_apply, Dynamics.oneSidedShift_apply, symbolicCodingMap_apply,
    Function.iterate_succ_apply]

/-- Continuity of `symbolicCodingMap` on $\mathcal{O}_K$ with respect to the product topology of
discrete residue fields. -/
theorem continuous_symbolicCodingMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    Continuous (symbolicCodingMap p hn hmn hπ) := by
  refine continuous_pi fun i ↦ ?_
  exact continuous_residue_integerRing.comp
    ((continuous_restrictedRatMap hn hmn hπ).iterate i)

/-- Injectivity of `symbolicCodingMap`: if two points of $\mathcal{O}_K$ share the same symbolic
itinerary, their iterates stay in the same residue ball at every step, so the local scaling law
scales their distance by $(p^{1/e})^k \to \infty$, forcing $x = y$. -/
theorem injective_symbolicCodingMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    Function.Injective (symbolicCodingMap p hn hmn hπ) := by
  intro x y hxy
  set φ₀ := restrictedRatMap p hn hmn hπ
  set r : ℝ := (p : ℝ) ^ ((1 : ℝ) / TauCeti.absoluteRamificationIndex K p)
  have hp_gt : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have he_pos : (0 : ℝ) < TauCeti.absoluteRamificationIndex K p :=
    Nat.cast_pos.mpr (TauCeti.absoluteRamificationIndex_pos K p)
  have hr_gt : 1 < r := Real.one_lt_rpow hp_gt (one_div_pos.mpr he_pos)
  have hdist_lt_one : ∀ k : ℕ, padicAbs p K (((φ₀^[k] x : 𝒪[K]) : K) -
      ((φ₀^[k] y : 𝒪[K]) : K)) < 1 := fun k ↦ by
    have hk := congrFun hxy k
    simp only [symbolicCodingMap_apply] at hk
    have hmem : φ₀^[k] x - φ₀^[k] y ∈ 𝓂[K] := by
      rwa [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    simpa only [AddSubgroupClass.coe_sub] using
      (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) (φ₀^[k] x - φ₀^[k] y)).mp hmem
  have hscale : ∀ k : ℕ, padicAbs p K (((φ₀^[k] x : 𝒪[K]) : K) -
      ((φ₀^[k] y : 𝒪[K]) : K)) = r ^ k * padicAbs p K ((x : K) - (y : K)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        lemma_3_1_local_scaling hn hmn hπ (hdist_lt_one k), ih, pow_succ']
      ring
  by_contra hne
  have hne_K : (x : K) ≠ (y : K) := fun h ↦ hne (Subtype.ext h)
  have hd_pos : 0 < padicAbs p K ((x : K) - (y : K)) :=
    (padicAbs_pos_iff (p := p)).mpr (sub_ne_zero.mpr hne_K)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / padicAbs p K ((x : K) - (y : K))) hr_gt
  have hgt1 : 1 < r ^ k * padicAbs p K ((x : K) - (y : K)) :=
    (div_lt_iff₀ hd_pos).mp hk
  have hlt1 := hdist_lt_one k
  rw [hscale k] at hlt1
  exact (hlt1.trans hgt1).false

/-- Local surjectivity on residue cosets: for every residue class $c \in \kappa_K$ and target
$w \in \mathcal{O}_K$, there exists $z \in \mathcal{O}_K$ with $\bar{z} = c$ and
`restrictedRatMap p hn hmn hπ z = w`. -/
theorem surjective_restrictedRatMap_on_residue_ball {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (c : 𝓀[K]) (w : 𝒪[K]) :
    ∃ z : 𝒪[K], residue 𝒪[K] z = c ∧ restrictedRatMap p hn hmn hπ z = w := by
  classical
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible K π).mp hπ
  obtain ⟨hπ_pos, hπ_lt⟩ := padicAbs_irreducible_pos_lt_one (p := p) hϖ
  rw [hϖπ] at hπ_pos hπ_lt
  have hinv : padicAbs p K (π : K)⁻¹ =
      (p : ℝ) ^ ((1 : ℝ) / TauCeti.absoluteRamificationIndex K p) :=
    padicAbs_inv_uniformizer hπ
  have hmul_inv : (p : ℝ) ^ ((1 : ℝ) / TauCeti.absoluteRamificationIndex K p) *
      padicAbs p K (π : K) = 1 := by
    rw [← hinv, ← padicAbs_mul, inv_mul_cancel₀ π.ne_zero, padicAbs_one]
  set φ₀ := restrictedRatMap p hn hmn hπ
  obtain ⟨x₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hexists_approx : ∀ k : ℕ, ∃ z : 𝒪[K], z - x₀ ∈ 𝓂[K] ∧ φ₀ z - w ∈ 𝓂[K] ^ k := by
    intro k
    let targetQuot := 𝒪[K] ⧸ (𝓂[K] ^ k)
    let liftDom : targetQuot → {m : 𝒪[K] // m ∈ 𝓂[K]} := fun q ↦
      let y : 𝒪[K] := Quot.out q
      ⟨ϖ * y, by
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
        exact dvd_mul_right ϖ y⟩
    have hlift_inj : ∀ q₁ q₂ : targetQuot, q₁ ≠ q₂ →
        Ideal.Quotient.mk (𝓂[K] ^ k) (φ₀ (x₀ + (liftDom q₁).1)) ≠
          Ideal.Quotient.mk (𝓂[K] ^ k) (φ₀ (x₀ + (liftDom q₂).1)) := by
      intro q₁ q₂ hne heq_img
      have hdiff_img : φ₀ (x₀ + (liftDom q₁).1) - φ₀ (x₀ + (liftDom q₂).1) ∈ 𝓂[K] ^ k :=
        Ideal.Quotient.eq.mp heq_img
      have hle_img : padicAbs p K
          (((φ₀ (x₀ + (liftDom q₁).1) : 𝒪[K]) : K) -
            ((φ₀ (x₀ + (liftDom q₂).1) : 𝒪[K]) : K)) ≤ padicAbs p K (π : K) ^ k := by
        simpa only [AddSubgroupClass.coe_sub] using
          (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ _ k).mp hdiff_img
      have hxy_lt1 : padicAbs p K
          (((x₀ + (liftDom q₁).1 : 𝒪[K]) : K) - ((x₀ + (liftDom q₂).1 : 𝒪[K]) : K)) < 1 := by
        have hsub : (x₀ + (liftDom q₁).1 : 𝒪[K]) - (x₀ + (liftDom q₂).1) =
            (liftDom q₁).1 - (liftDom q₂).1 := by ring
        have hmem_m : (x₀ + (liftDom q₁).1 : 𝒪[K]) - (x₀ + (liftDom q₂).1) ∈ 𝓂[K] := by
          rw [hsub]; exact Ideal.sub_mem _ (liftDom q₁).2 (liftDom q₂).2
        simpa only [AddSubgroupClass.coe_sub] using
          (mem_maximalIdeal_iff_padicAbs_lt_one (p := p) _).mp hmem_m
      have hscale := lemma_3_1_local_scaling (p := p) hn hmn hπ hxy_lt1
      rw [hscale] at hle_img
      set y₁ : 𝒪[K] := Quot.out q₁
      set y₂ : 𝒪[K] := Quot.out q₂
      have hsub_ϖ : ((x₀ + (liftDom q₁).1 : 𝒪[K]) : K) - ((x₀ + (liftDom q₂).1 : 𝒪[K]) : K) =
          (ϖ : K) * ((y₁ : K) - (y₂ : K)) := by
        dsimp [liftDom, y₁, y₂]
        ring
      have hϖ_abs : padicAbs p K (ϖ : K) = padicAbs p K (π : K) := by rw [hϖπ]
      rw [hsub_ϖ, padicAbs_mul, hϖ_abs, ← mul_assoc, hmul_inv, one_mul] at hle_img
      have hy_mem : y₁ - y₂ ∈ 𝓂[K] ^ k := by
        refine (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ
          (y₁ - y₂) k).mpr ?_
        simpa only [AddSubgroupClass.coe_sub] using hle_img
      have hq_eq : Ideal.Quotient.mk (𝓂[K] ^ k) y₁ = Ideal.Quotient.mk (𝓂[K] ^ k) y₂ :=
        Ideal.Quotient.eq.mpr hy_mem
      have h1 : Ideal.Quotient.mk (𝓂[K] ^ k) y₁ = q₁ := Quot.out_eq q₁
      have h2 : Ideal.Quotient.mk (𝓂[K] ^ k) y₂ = q₂ := Quot.out_eq q₂
      exact hne (h1.symm.trans (hq_eq.trans h2))
    have hfin_card : Nat.card targetQuot = (p ^ TauCeti.inertiaDegree ℚ_[p] K) ^ k := by
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow k,
        natCard_residueField_eq p K]
    have hcard_pos : 0 < (p ^ TauCeti.inertiaDegree ℚ_[p] K) ^ k :=
      pow_pos (pow_pos (Fact.out : p.Prime).pos _) k
    have hfin : Finite targetQuot :=
      Nat.finite_of_card_ne_zero (by rw [hfin_card]; exact hcard_pos.ne')
    let _instFinQ : Fintype targetQuot := Fintype.ofFinite targetQuot
    let stepMap : targetQuot → targetQuot :=
      fun q ↦ Ideal.Quotient.mk (𝓂[K] ^ k) (φ₀ (x₀ + (liftDom q).1))
    have hinj_step : Function.Injective stepMap := by
      intro q₁ q₂ h
      by_contra hne
      exact hlift_inj q₁ q₂ hne h
    have hsurj_step : Function.Surjective stepMap := Finite.injective_iff_surjective.mp hinj_step
    obtain ⟨q, hq⟩ := hsurj_step (Ideal.Quotient.mk (𝓂[K] ^ k) w)
    refine ⟨x₀ + (liftDom q).1, ?_, ?_⟩
    · simp [(liftDom q).2]
    · exact Ideal.Quotient.eq.mp hq
  let C : ℕ → Set ↥𝒪[K] := fun k ↦
    {z : ↥𝒪[K] | z - x₀ ∈ 𝓂[K] ∧ φ₀ z - w ∈ 𝓂[K] ^ k}
  have hC_nonempty : ∀ k, (C k).Nonempty := fun k ↦ by
    obtain ⟨z, hz1, hz2⟩ := hexists_approx k
    exact ⟨z, hz1, hz2⟩
  have hC_closed : ∀ k, IsClosed (C k) := fun k ↦ by
    have h1 : IsClosed {z : ↥𝒪[K] | z - x₀ ∈ 𝓂[K]} := by
      have hpre : {z : ↥𝒪[K] | z - x₀ ∈ 𝓂[K]} =
          (fun z : ↥𝒪[K] ↦ z - x₀) ⁻¹' ((𝓂[K] ^ 1 : Ideal ↥𝒪[K]) : Set ↥𝒪[K]) := by
        ext z; simp
      rw [hpre]
      exact (isClosed_maximalIdeal_pow 1).preimage (continuous_id.sub continuous_const)
    have h2 : IsClosed {z : ↥𝒪[K] | φ₀ z - w ∈ 𝓂[K] ^ k} :=
      (isClosed_maximalIdeal_pow k).preimage
        ((continuous_restrictedRatMap hn hmn hπ).sub continuous_const)
    exact h1.inter h2
  have hC_dir : Directed (· ⊇ ·) C := fun k₁ k₂ ↦
    ⟨max k₁ k₂,
      fun z hz ↦ ⟨hz.1, Ideal.pow_le_pow_right (le_max_left _ _) hz.2⟩,
      fun z hz ↦ ⟨hz.1, Ideal.pow_le_pow_right (le_max_right _ _) hz.2⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hC_dir hC_nonempty (fun k ↦ (hC_closed k).isCompact) hC_closed
  rw [mem_iInter] at hz
  refine ⟨z, ?_, ?_⟩
  · have hz0 := (hz 0).1
    change residue 𝒪[K] z = residue 𝒪[K] x₀
    rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  · apply Subtype.ext
    rw [← sub_eq_zero, ← padicAbs_eq_zero_iff (p := p)]
    refine le_antisymm ?_ (padicAbs_nonneg _)
    by_contra! hpos
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hπ_lt
    have hzk := (mem_maximalIdeal_pow_iff_padicAbs_le_of_isUniformizer (p := p) hπ
      (φ₀ z - w) k).mp (hz k).2
    have hle : padicAbs p K (((φ₀ z : 𝒪[K]) : K) - (w : K)) ≤ padicAbs p K (π : K) ^ k := by
      simpa only [AddSubgroupClass.coe_sub] using hzk
    exact (hle.trans_lt hk).false

/-- Surjectivity of `symbolicCodingMap` onto $\kappa_K^{\mathbb{N}}$: finite prefixes are realized
by backward induction using `surjective_restrictedRatMap_on_residue_ball`, and compactness of
$\mathcal{O}_K$ yields a point realizing the full infinite sequence. -/
theorem surjective_symbolicCodingMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    Function.Surjective (symbolicCodingMap p hn hmn hπ) := by
  intro s
  have hprefix : ∀ N : ℕ, ∀ t : ℕ → 𝓀[K],
      ∃ z : 𝒪[K], ∀ i < N, symbolicCodingMap p hn hmn hπ z i = t i := by
    intro N
    induction N with
    | zero => exact fun _ ↦ ⟨0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro t
      obtain ⟨w, hw⟩ := ih (Dynamics.oneSidedShift t)
      obtain ⟨z, hzc, hzw⟩ :=
        surjective_restrictedRatMap_on_residue_ball (p := p) hn hmn hπ (t 0) w
      refine ⟨z, fun i hi ↦ ?_⟩
      cases i with
      | zero => simpa [symbolicCodingMap_apply] using hzc
      | succ j =>
        have hj : j < N := Nat.lt_of_succ_lt_succ hi
        have hsem := congrFun (semiconj_symbolicCodingMap (p := p) hn hmn hπ z) j
        rw [Dynamics.oneSidedShift_apply] at hsem
        rw [← hsem, hzw, hw j hj, Dynamics.oneSidedShift_apply]
  let F : ℕ → Set ↥𝒪[K] := fun N ↦
    {z : ↥𝒪[K] | ∀ i < N, symbolicCodingMap p hn hmn hπ z i = s i}
  have hF_nonempty : ∀ N, (F N).Nonempty := fun N ↦ by
    obtain ⟨z, hz⟩ := hprefix N s
    exact ⟨z, hz⟩
  have hF_closed : ∀ N, IsClosed (F N) := fun N ↦ by
    have heq : F N = ⋂ i : Fin N,
        (fun z : ↥𝒪[K] ↦ symbolicCodingMap p hn hmn hπ z i.1) ⁻¹' {s i.1} := by
      ext z
      simp only [F, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_singleton.preimage ?_
    exact (continuous_apply i.1).comp (continuous_symbolicCodingMap hn hmn hπ)
  have hF_dir : Directed (· ⊇ ·) F := fun N₁ N₂ ↦
    ⟨max N₁ N₂,
      fun z hz i hi ↦ hz i (hi.trans_le (le_max_left _ _)),
      fun z hz i hi ↦ hz i (hi.trans_le (le_max_right _ _))⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    hF_dir hF_nonempty (fun N ↦ (hF_closed N).isCompact) hF_closed
  rw [mem_iInter] at hz
  exact ⟨z, funext fun i ↦ hz (i + 1) i (Nat.lt_succ_self i)⟩

/-- `symbolicCodingMap` is a `Dynamics.IsTopologicalSemiconj` from `restrictedRatMap` to
`Dynamics.oneSidedShift`. -/
theorem isTopologicalSemiconj_symbolicCodingMap {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    let _instTop : TopologicalSpace 𝓀[K] := residueFieldDiscreteTopologicalSpace K
    Dynamics.IsTopologicalSemiconj (symbolicCodingMap p hn hmn hπ)
      (restrictedRatMap p hn hmn hπ) (Dynamics.oneSidedShift (A := 𝓀[K])) :=
  ⟨continuous_symbolicCodingMap hn hmn hπ,
    surjective_symbolicCodingMap hn hmn hπ,
    semiconj_symbolicCodingMap hn hmn hπ⟩

variable (p) in
/-- Homeomorphism $H : \mathcal{O}_K \simeq_t \kappa_K^{\mathbb{N}}$ conjugating
$(\mathcal{O}_K, \phi)$ to the one-sided full shift $(\kappa_K^{\mathbb{N}}, \sigma)$. -/
noncomputable def symbolicConjugacy {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    let _instTop : TopologicalSpace 𝓀[K] := residueFieldDiscreteTopologicalSpace K
    ↥𝒪[K] ≃ₜ (ℕ → 𝓀[K]) := by
  let _instTop : TopologicalSpace 𝓀[K] := residueFieldDiscreteTopologicalSpace K
  have _instDisc : DiscreteTopology 𝓀[K] := ⟨rfl⟩
  let _instMS : MetricSpace (ℕ → 𝓀[K]) := Dynamics.oneSidedShiftMetricSpace 𝓀[K]
  exact (isTopologicalSemiconj_symbolicCodingMap (p := p) hn hmn hπ).homeomorphOfInjective
    (injective_symbolicCodingMap hn hmn hπ)

variable (p) in
/-- Evaluating `symbolicConjugacy` applies `symbolicCodingMap`. -/
@[simp]
lemma symbolicConjugacy_apply {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) (z : 𝒪[K]) :
    symbolicConjugacy p hn hmn hπ z = symbolicCodingMap p hn hmn hπ z := rfl

variable (p) in
/-- `symbolicConjugacy` is a topological conjugacy from `restrictedRatMap` on $\mathcal{O}_K$ to
`Dynamics.oneSidedShift` on $\kappa_K^{\mathbb{N}}$. -/
theorem isTopologicalConjugacy_symbolicConjugacy {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    let _instTop : TopologicalSpace 𝓀[K] := residueFieldDiscreteTopologicalSpace K
    (symbolicConjugacy p hn hmn hπ).IsTopologicalConjugacy
      (restrictedRatMap p hn hmn hπ) (Dynamics.oneSidedShift (A := 𝓀[K])) :=
  semiconj_symbolicCodingMap hn hmn hπ

variable (p) in
/-- $(\mathcal{O}_K, \phi)$ and $(\kappa_K^{\mathbb{N}}, \sigma)$ are topologically conjugate via
`Dynamics.IsTopologicallyConjugate`. -/
theorem isTopologicallyConjugate_restrictedRatMap_oneSidedShift {m n : ℕ} (hn : 1 ≤ n)
    (hmn : n < m) {π : Kˣ} (hπ : TauCeti.IsUniformizer K π) :
    let _instTop : TopologicalSpace 𝓀[K] := residueFieldDiscreteTopologicalSpace K
    Dynamics.IsTopologicallyConjugate
      (restrictedRatMap p hn hmn hπ) (Dynamics.oneSidedShift (A := 𝓀[K])) :=
  ⟨symbolicConjugacy p hn hmn hπ, isTopologicalConjugacy_symbolicConjugacy p hn hmn hπ⟩

end SymbolicDynamicsOnIntegerRing

end Papers.arxiv_2401_06314
