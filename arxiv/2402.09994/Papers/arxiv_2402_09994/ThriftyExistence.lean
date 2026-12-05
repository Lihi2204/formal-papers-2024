module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Yixin Tao, László A. Végh,
   "Approximating Competitive Equilibrium by Nash Welfare", arXiv:2402.09994 (v3),
   https://arxiv.org/abs/2402.09994v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09994.Market
public import Papers.arxiv_2402_09994.Separable
public import Papers.arxiv_2402_09994.NetworkUtility

import PaperLib.Optimization.GameTheory.Kakutani

/-!
# Existence of Thrifty Equilibria and Utility Class Containment (`arxiv-2402.09994`)

Existence of thrifty competitive equilibria for Fisher markets with continuous monotone concave
utilities (`setting.tex` Section 2.2, Lemma 2.12, lines 162--164), a discontinuity sharpness
example showing continuity in Definition 2.2 is essential for thrifty equilibrium existence, and
the utility-class containment and separation relationships illustrated in Figure 1
(`\label{fig:containment}`, `intro.tex` lines 69--73, `picture.jpg`).

## Main declarations

- **Thrifty competitive equilibrium existence**:
  `exists_isThriftyCompetitiveEquilibrium`,
  `exists_not_exists_isThriftyCompetitiveEquilibrium_discontinuous`.
- **Bounded linear, WGS, and homogeneous classes (`fig:containment`)**: `boundedLinearUtility`,
  `IsWeakGrossSubstitutes`, `IsPositivelyHomogeneous`,
  `isUtilityFun_boundedLinearUtility`, `isGeneralizedNetworkUtility_boundedLinearUtility`,
  `isSigmaGaleSubstitutes_boundedLinearUtility`, `IsSigmaGaleSubstitutes.to_isGaleSubstitutes`,
  `isWeakGrossSubstitutes_linearUtility`, `isPositivelyHomogeneous_linearUtility`,
  `isSigmaGaleSubstitutes_linearUtility`,
  `boundedLinear_isSigmaGaleSubstitutes_not_wgs_not_homogeneous`,
  `leontiefUtility2`, `leontiefUtility2_homogeneous_not_wgs_not_gale`,
  `cappedLeontiefUtility2`, `cappedLeontiefUtility2_concave_not_gale_not_wgs_not_homogeneous`.

## Source correspondence

- `setting.tex`, Section 2.2 (`\label{sec:prelim}`, Lemma 2.12,
  lines 162--164): `exists_isThriftyCompetitiveEquilibrium`.
- `intro.tex`, lines 10--12, 16--18, 21, and Figure 1
  (`\label{fig:containment}`, lines 69--73, `picture.jpg`): `boundedLinearUtility`,
  `IsWeakGrossSubstitutes`, `IsPositivelyHomogeneous`, and containment/separation results.

## Formalization notes

- `setting.tex` (`arXiv:2402.09994v3`, Definition 2.2 `\label{def:utility-function}`,
  lines 14--16): `v3` added continuity on $\mathbb{R}_{\ge 0}^{\mathcal{M}}$ to the definition of
  a utility function (`IsUtilityFun.continuousOn`), so `exists_isThriftyCompetitiveEquilibrium`
  requires no extra continuity hypothesis beyond `FisherMarket`, while
  `exists_not_exists_isThriftyCompetitiveEquilibrium_discontinuous` shows why continuity in
  Definition 2.2 is essential.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2402_09994

/-! ### 1. Existence of thrifty competitive equilibria via Kakutani's fixed-point theorem -/

section ThriftyExistence

private noncomputable def priceObjective {A M : Type*} [Fintype A] [Fintype M]
    (x : A → M → ℝ) (p : M → ℝ) : ℝ :=
  ∑ j : M, p j * ((∑ i : A, x i j) - 1)

private noncomputable def boxBudget {M : Type*} [Fintype M] (B_box : Set (M → ℝ))
    (p : M → ℝ) (b : ℝ) : Set (M → ℝ) :=
  {y ∈ B_box | p ⬝ᵥ y ≤ b}

private noncomputable def boxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) (B_box : Set (M → ℝ)) (i : A) (p : M → ℝ) : Set (M → ℝ) :=
  {y ∈ boxBudget B_box p (FM.b i) |
    ∀ z ∈ boxBudget B_box p (FM.b i), FM.u i z ≤ FM.u i y}

private noncomputable def thriftyBoxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) (B_box : Set (M → ℝ)) (i : A) (p : M → ℝ) : Set (M → ℝ) :=
  {y ∈ boxDemand FM B_box i p | ∀ z ∈ boxDemand FM B_box i p, p ⬝ᵥ y ≤ p ⬝ᵥ z}

private lemma continuous_priceObjective {A M : Type*} [Fintype A] [Fintype M] :
    Continuous (Function.uncurry (priceObjective (A := A) (M := M))) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  refine ((continuous_apply j).comp continuous_snd).mul ?_
  refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).sub continuous_const
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

private lemma continuous_dotProduct_pair {M : Type*} [Fintype M] :
    Continuous (fun q : (M → ℝ) × (M → ℝ) ↦ q.1 ⬝ᵥ q.2) := by
  simp only [dotProduct]
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((continuous_apply j).comp continuous_fst).mul
    ((continuous_apply j).comp continuous_snd)

private lemma quasiconcaveOn_priceObjective {A M : Type*} [Fintype A] [Fintype M]
    {P : Set (M → ℝ)} (hP : Convex ℝ P) (x : A → M → ℝ) :
    QuasiconcaveOn ℝ P (priceObjective x) := by
  intro r p₁ hp₁ p₂ hp₂ a c ha hc hac
  refine ⟨hP hp₁.1 hp₂.1 ha hc hac, ?_⟩
  have hlin : priceObjective x (a • p₁ + c • p₂) =
      a * priceObjective x p₁ + c * priceObjective x p₂ := by
    simp only [priceObjective, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin]
  have hle₁ : a * r ≤ a * priceObjective x p₁ := mul_le_mul_of_nonneg_left hp₁.2 ha
  have hle₂ : c * r ≤ c * priceObjective x p₂ := mul_le_mul_of_nonneg_left hp₂.2 hc
  have hsum : a * r + c * r = r := by rw [← add_mul, hac, one_mul]
  linarith

private lemma boxDemand_subset_box {A M : Type*} [Fintype A] [Fintype M]
    {FM : FisherMarket A M} {B_box : Set (M → ℝ)} {i : A} {p : M → ℝ} :
    boxDemand FM B_box i p ⊆ B_box :=
  fun _ hy ↦ hy.1.1

private lemma nonempty_boxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {B_box : Set (M → ℝ)} (hB_comp : IsCompact B_box)
    (hB_nn : B_box ⊆ nonnegOrthant M) (h0B : (0 : M → ℝ) ∈ B_box) (i : A) (p : M → ℝ) :
    (boxDemand FM B_box i p).Nonempty := by
  let S : Set (M → ℝ) := boxBudget B_box p (FM.b i)
  have hS_ne : S.Nonempty := ⟨0, h0B, by simp [(FM.b_pos i).le]⟩
  have hS_closed : IsClosed (B_box ∩ {y : M → ℝ | p ⬝ᵥ y ≤ FM.b i}) :=
    hB_comp.isClosed.inter (isClosed_le
      (continuous_dotProduct_pair.comp (continuous_const.prodMk continuous_id)) continuous_const)
  have hS_comp : IsCompact S := hB_comp.of_isClosed_subset hS_closed fun _ hy ↦ hy.1
  have hS_cont : ContinuousOn (FM.u i) S :=
    (FM.u_util i).continuousOn.mono (fun _ hy ↦ hB_nn hy.1)
  obtain ⟨y, hyS, hy_max⟩ := hS_comp.exists_isMaxOn hS_ne hS_cont
  exact ⟨y, hyS, isMaxOn_iff.mp hy_max⟩

private lemma convex_boxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {B_box : Set (M → ℝ)} (hB_conv : Convex ℝ B_box)
    (hB_nn : B_box ⊆ nonnegOrthant M) (i : A) (p : M → ℝ) :
    Convex ℝ (boxDemand FM B_box i p) := by
  rintro y₁ ⟨⟨hy₁B, hy₁b⟩, hy₁_max⟩ y₂ ⟨⟨hy₂B, hy₂b⟩, hy₂_max⟩ a c ha hc hac
  have hyB : a • y₁ + c • y₂ ∈ B_box := hB_conv hy₁B hy₂B ha hc hac
  have hyb : p ⬝ᵥ (a • y₁ + c • y₂) ≤ FM.b i := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hy₁b ha
    have h2 := mul_le_mul_of_nonneg_left hy₂b hc
    have hsum : a * FM.b i + c * FM.b i = FM.b i := by rw [← add_mul, hac, one_mul]
    linarith
  refine ⟨⟨hyB, hyb⟩, fun z hz ↦ ?_⟩
  have hconc := (FM.u_util i).concaveOn.2 (hB_nn hy₁B) (hB_nn hy₂B) ha hc hac
  simp only [smul_eq_mul] at hconc
  have hz₁ := mul_le_mul_of_nonneg_left (hy₁_max z hz) ha
  have hz₂ := mul_le_mul_of_nonneg_left (hy₂_max z hz) hc
  have hsum : a * FM.u i z + c * FM.u i z = FM.u i z := by rw [← add_mul, hac, one_mul]
  linarith

private lemma hasClosedGraphOn_boxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {P B_box : Set (M → ℝ)} (hB_conv : Convex ℝ B_box)
    (hB_nn : B_box ⊆ nonnegOrthant M) (h0B : (0 : M → ℝ) ∈ B_box) (i : A) :
    GameTheory.HasClosedGraphOn P B_box (boxDemand FM B_box i) := by
  rw [GameTheory.hasClosedGraphOn_iff]
  have heq : {q : ↥P × ↥B_box | (q.2 : M → ℝ) ∈ boxDemand FM B_box i (q.1 : M → ℝ)} =
      {q : ↥P × ↥B_box | (q.1 : M → ℝ) ⬝ᵥ (q.2 : M → ℝ) ≤ FM.b i} ∩
        ⋂ z : ↥B_box, ({q : ↥P × ↥B_box | FM.b i ≤ (q.1 : M → ℝ) ⬝ᵥ (z : M → ℝ)} ∪
          {q : ↥P × ↥B_box | FM.u i (z : M → ℝ) ≤ FM.u i (q.2 : M → ℝ)}) := by
    ext ⟨p, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · intro hy
      refine ⟨hy.1.2, fun z ↦ ?_⟩
      rcases le_or_gt (FM.b i) (p.1 ⬝ᵥ z.1) with hge | hlt
      · exact Or.inl hge
      · exact Or.inr (hy.2 z.1 ⟨z.2, hlt.le⟩)
    · rintro ⟨hpy, hz_all⟩
      refine ⟨⟨y.2, hpy⟩, fun w ⟨hwB, hwb⟩ ↦ ?_⟩
      let g : ℝ → M → ℝ := fun t ↦ (1 - t) • w
      have hg_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t ∈ B_box := fun t ht ↦ by
        have hconv := hB_conv h0B hwB ht.1.le (sub_nonneg.mpr ht.2.le) (add_sub_cancel t 1)
        simpa [g] using hconv
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, FM.u i (g t) ≤ FM.u i y.1 := by
        refine eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
        have hgt_B : g t ∈ B_box := hg_mem t ht
        have hdot_lt : p.1 ⬝ᵥ g t < FM.b i := by
          simp only [g, dotProduct_smul, smul_eq_mul]
          have h1 : (1 - t) * (p.1 ⬝ᵥ w) ≤ (1 - t) * FM.b i :=
            mul_le_mul_of_nonneg_left hwb (sub_nonneg.mpr ht.2.le)
          have h2 : (1 - t) * FM.b i < FM.b i := by nlinarith [FM.b_pos i, ht.1]
          exact lt_of_le_of_lt h1 h2
        rcases hz_all ⟨g t, hgt_B⟩ with hbad | hgood
        · exact absurd hbad (not_le_of_gt hdot_lt)
        · exact hgood
      have hg_tend : Tendsto g (𝓝[>] 0) (𝓝[nonnegOrthant M] w) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous g := (continuous_const.sub continuous_id).smul continuous_const
          simpa [g] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · exact eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ hB_nn (hg_mem t ht)
      exact le_of_tendsto (((FM.u_util i).continuousOn w (hB_nn hwB)).tendsto.comp hg_tend) hev
  rw [heq]
  have hdot_cont : Continuous (fun q : ↥P × ↥B_box ↦ (q.1 : M → ℝ) ⬝ᵥ (q.2 : M → ℝ)) :=
    continuous_dotProduct_pair.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hu_cont : Continuous (fun q : ↥P × ↥B_box ↦ FM.u i (q.2 : M → ℝ)) :=
    (FM.u_util i).continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
      fun q ↦ hB_nn q.2.2
  refine (isClosed_le hdot_cont continuous_const).inter (isClosed_iInter fun z ↦ ?_)
  have hz_cont : Continuous (fun q : ↥P × ↥B_box ↦ (q.1 : M → ℝ) ⬝ᵥ (z : M → ℝ)) :=
    continuous_dotProduct_pair.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  exact (isClosed_le continuous_const hz_cont).union (isClosed_le continuous_const hu_cont)

private lemma isCompact_boxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {P B_box : Set (M → ℝ)} (hB_comp : IsCompact B_box) {i : A}
    (hclosed : GameTheory.HasClosedGraphOn P B_box (boxDemand FM B_box i))
    {p : M → ℝ} (hp : p ∈ P) : IsCompact (boxDemand FM B_box i p) := by
  have : CompactSpace ↥B_box := isCompact_iff_compactSpace.mp hB_comp
  have hG : IsClosed {q : ↥P × ↥B_box | (q.2 : M → ℝ) ∈ boxDemand FM B_box i (q.1 : M → ℝ)} :=
    GameTheory.hasClosedGraphOn_iff.mp hclosed
  let S : Set ↥B_box := (fun y : ↥B_box ↦ ((⟨p, hp⟩ : ↥P), y)) ⁻¹'
    {q : ↥P × ↥B_box | (q.2 : M → ℝ) ∈ boxDemand FM B_box i (q.1 : M → ℝ)}
  have hS_comp : IsCompact S :=
    (hG.preimage (continuous_const.prodMk continuous_id)).isCompact
  have himg : ((↑) : ↥B_box → M → ℝ) '' S = boxDemand FM B_box i p := by
    ext y
    simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨boxDemand_subset_box hy, hy⟩⟩
  rw [← himg]
  exact hS_comp.image continuous_subtype_val

private lemma nonempty_thriftyBoxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {B_box : Set (M → ℝ)} (i : A) (p : M → ℝ)
    (hne : (boxDemand FM B_box i p).Nonempty)
    (hcomp : IsCompact (boxDemand FM B_box i p)) :
    (thriftyBoxDemand FM B_box i p).Nonempty := by
  have hdot_cont : Continuous (fun y : M → ℝ ↦ p ⬝ᵥ y) := by
    simp only [dotProduct]; fun_prop
  obtain ⟨y, hy_dem, hy_min⟩ := hcomp.exists_isMinOn hne hdot_cont.continuousOn
  exact ⟨y, hy_dem, isMinOn_iff.mp hy_min⟩

private lemma convex_thriftyBoxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {B_box : Set (M → ℝ)} {i : A} {p : M → ℝ}
    (hdem_conv : Convex ℝ (boxDemand FM B_box i p)) :
    Convex ℝ (thriftyBoxDemand FM B_box i p) := by
  rintro y₁ ⟨hy₁_dem, hy₁_min⟩ y₂ ⟨hy₂_dem, hy₂_min⟩ a c ha hc hac
  refine ⟨hdem_conv hy₁_dem hy₂_dem ha hc hac, fun z hz ↦ ?_⟩
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hy₁_min z hz) ha
  have h2 := mul_le_mul_of_nonneg_left (hy₂_min z hz) hc
  have hsum : a * (p ⬝ᵥ z) + c * (p ⬝ᵥ z) = p ⬝ᵥ z := by rw [← add_mul, hac, one_mul]
  linarith

private lemma hasClosedGraphOn_thriftyBoxDemand {A M : Type*} [Fintype A] [Fintype M]
    (FM : FisherMarket A M) {P B_box : Set (M → ℝ)} (hB_conv : Convex ℝ B_box)
    (hB_nn : B_box ⊆ nonnegOrthant M) {i : A}
    (hdem_closed : GameTheory.HasClosedGraphOn P B_box (boxDemand FM B_box i)) :
    GameTheory.HasClosedGraphOn P B_box (thriftyBoxDemand FM B_box i) := by
  rw [GameTheory.hasClosedGraphOn_iff]
  let MaxSet : Set (M → ℝ) := {z ∈ B_box | ∀ w ∈ B_box, FM.u i w ≤ FM.u i z}
  have hstrict_max : ∀ {p y : M → ℝ}, y ∈ boxDemand FM B_box i p → p ⬝ᵥ y < FM.b i →
      y ∈ MaxSet := by
    intro p y hy_dem hlt
    refine ⟨hy_dem.1.1, fun w hwB ↦ ?_⟩
    by_contra hlt_u
    push Not at hlt_u
    rcases le_or_gt (p ⬝ᵥ w) (FM.b i) with hwb | hwb
    · exact absurd (hy_dem.2 w ⟨hwB, hwb⟩) (not_le_of_gt hlt_u)
    · have hden : 0 < p ⬝ᵥ w - p ⬝ᵥ y := sub_pos.mpr (lt_trans hlt hwb)
      set t : ℝ := (FM.b i - p ⬝ᵥ y) / (p ⬝ᵥ w - p ⬝ᵥ y)
      have ht0 : 0 < t := div_pos (sub_pos.mpr hlt) hden
      have ht1 : t < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hwb (p ⬝ᵥ y))
      let z' : M → ℝ := (1 - t) • y + t • w
      have hz'B : z' ∈ B_box := hB_conv hy_dem.1.1 hwB (sub_nonneg.mpr ht1.le) ht0.le
        (sub_add_cancel 1 t)
      have hz'b : p ⬝ᵥ z' ≤ FM.b i := by
        simp only [z', dotProduct_add, dotProduct_smul, smul_eq_mul, t]
        have heq : (1 - (FM.b i - p ⬝ᵥ y) / (p ⬝ᵥ w - p ⬝ᵥ y)) * (p ⬝ᵥ y) +
            ((FM.b i - p ⬝ᵥ y) / (p ⬝ᵥ w - p ⬝ᵥ y)) * (p ⬝ᵥ w) = FM.b i := by
          field_simp [hden.ne']; ring
        exact heq.le
      have hconc := (FM.u_util i).concaveOn.2 (hB_nn hy_dem.1.1) (hB_nn hwB)
        (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconc
      have hult : FM.u i y < FM.u i z' := lt_of_lt_of_le (by nlinarith) hconc
      exact absurd (hy_dem.2 z' ⟨hz'B, hz'b⟩) (not_le_of_gt hult)
  have heq : {q : ↥P × ↥B_box | (q.2 : M → ℝ) ∈ thriftyBoxDemand FM B_box i (q.1 : M → ℝ)} =
      {q : ↥P × ↥B_box | (q.2 : M → ℝ) ∈ boxDemand FM B_box i (q.1 : M → ℝ)} ∩
        ⋂ z : ↥MaxSet, ({q : ↥P × ↥B_box | FM.b i ≤ (q.1 : M → ℝ) ⬝ᵥ (z : M → ℝ)} ∪
          {q : ↥P × ↥B_box |
            (q.1 : M → ℝ) ⬝ᵥ (q.2 : M → ℝ) ≤ (q.1 : M → ℝ) ⬝ᵥ (z : M → ℝ)}) := by
    ext ⟨p, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hy_dem, hy_min⟩
      refine ⟨hy_dem, fun z ↦ ?_⟩
      rcases le_or_gt (FM.b i) (p.1 ⬝ᵥ z.1) with hge | hlt
      · exact Or.inl hge
      · exact Or.inr (hy_min z.1 ⟨⟨z.2.1, hlt.le⟩, fun w hw ↦ z.2.2 w hw.1⟩)
    · rintro ⟨hy_dem, hz_all⟩
      refine ⟨hy_dem, fun z hz_dem ↦ ?_⟩
      rcases eq_or_lt_of_le hz_dem.1.2 with heqb | hltb
      · exact heqb ▸ hy_dem.1.2
      · rcases hz_all ⟨z, hstrict_max hz_dem hltb⟩ with hbad | hgood
        · exact absurd hbad (not_le_of_gt hltb)
        · exact hgood
  rw [heq]
  have hG : IsClosed {q : ↥P × ↥B_box | (q.2 : M → ℝ) ∈ boxDemand FM B_box i (q.1 : M → ℝ)} :=
    GameTheory.hasClosedGraphOn_iff.mp hdem_closed
  have hdot_qy : Continuous (fun q : ↥P × ↥B_box ↦ (q.1 : M → ℝ) ⬝ᵥ (q.2 : M → ℝ)) :=
    continuous_dotProduct_pair.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  refine hG.inter (isClosed_iInter fun z ↦ ?_)
  have hdot_qz : Continuous (fun q : ↥P × ↥B_box ↦ (q.1 : M → ℝ) ⬝ᵥ (z : M → ℝ)) :=
    continuous_dotProduct_pair.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  exact (isClosed_le continuous_const hdot_qz).union (isClosed_le hdot_qy hdot_qz)

/-- Every Fisher market with continuous monotone concave utility functions admits a thrifty
competitive equilibrium `(x, p)`. -/
theorem exists_isThriftyCompetitiveEquilibrium
    {A M : Type*} [Fintype A] [Fintype M] (FM : FisherMarket A M) :
    ∃ x p, FM.IsThriftyCompetitiveEquilibrium x p := by
  classical
  by_cases hA : Nonempty A
  · set B_tot : ℝ := ∑ i : A, FM.b i
    have hB_pos : 0 < B_tot := Finset.sum_pos (fun i _ ↦ FM.b_pos i) Finset.univ_nonempty
    let P : Set (M → ℝ) := {p ∈ nonnegOrthant M | ∑ j, p j ≤ B_tot}
    have h0P : (0 : M → ℝ) ∈ P := ⟨zero_mem_nonnegOrthant M, by simp [hB_pos.le]⟩
    have hP_ne : P.Nonempty := ⟨0, h0P⟩
    have hP_conv : Convex ℝ P := by
      rintro p₁ ⟨hp₁_nn, hp₁_s⟩ p₂ ⟨hp₂_nn, hp₂_s⟩ a c ha hc hac
      refine ⟨convex_nonnegOrthant M hp₁_nn hp₂_nn ha hc hac, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith
    have hP_closed : IsClosed P := by
      have hP_eq : P = (⋂ j : M, (fun p : M → ℝ ↦ p j) ⁻¹' Set.Ici 0) ∩
          ((fun p : M → ℝ ↦ ∑ j : M, p j) ⁻¹' Set.Iic B_tot) := by
        ext p
        simp [P]
      rw [hP_eq]
      exact (isClosed_iInter fun j ↦ isClosed_Ici.preimage (continuous_apply j)).inter
        (isClosed_Iic.preimage (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j))
    have hP_comp : IsCompact P :=
      (isCompact_univ_pi fun _ : M ↦ isCompact_Icc (a := (0 : ℝ)) (b := B_tot)).of_isClosed_subset
        hP_closed fun p hp j _ ↦ ⟨hp.1 j, le_trans
          (Finset.single_le_sum (fun k _ ↦ hp.1 k) (Finset.mem_univ j)) hp.2⟩
    let B_box : Set (M → ℝ) := Set.pi Set.univ fun _ : M ↦ Set.Icc (0 : ℝ) 2
    have h0B : (0 : M → ℝ) ∈ B_box := fun _ _ ↦ ⟨le_rfl, by norm_num⟩
    have hB_conv : Convex ℝ B_box := convex_pi fun _ _ ↦ convex_Icc 0 2
    have hB_comp : IsCompact B_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hB_nn : B_box ⊆ nonnegOrthant M := fun _ hy j ↦ (hy j trivial).1
    let X_box : Set (A → M → ℝ) := Set.pi Set.univ fun _ : A ↦ B_box
    have hX_ne : X_box.Nonempty := ⟨0, fun _ _ ↦ h0B⟩
    have hX_conv : Convex ℝ X_box := convex_pi fun _ _ ↦ hB_conv
    have hX_comp : IsCompact X_box := isCompact_univ_pi fun _ ↦ hB_comp
    let K : Set ((M → ℝ) × (A → M → ℝ)) := P ×ˢ X_box
    have hK_ne : K.Nonempty := hP_ne.prod hX_ne
    have hK_comp : IsCompact K := hP_comp.prod hX_comp
    have hK_conv : Convex ℝ K := hP_conv.prod hX_conv
    let F_price : (M → ℝ) × (A → M → ℝ) → Set (M → ℝ) :=
      fun q ↦ GameTheory.argmaxOn P priceObjective q.2
    let F_agent : (M → ℝ) × (A → M → ℝ) → Set (A → M → ℝ) :=
      fun q ↦ Set.pi Set.univ fun i ↦ thriftyBoxDemand FM B_box i q.1
    let F : (M → ℝ) × (A → M → ℝ) → Set ((M → ℝ) × (A → M → ℝ)) :=
      fun q ↦ F_price q ×ˢ F_agent q
    have hdem_closed : ∀ i, GameTheory.HasClosedGraphOn P B_box (boxDemand FM B_box i) :=
      fun i ↦ hasClosedGraphOn_boxDemand FM hB_conv hB_nn h0B i
    have hthrifty_closed : ∀ i,
        GameTheory.HasClosedGraphOn P B_box (thriftyBoxDemand FM B_box i) :=
      fun i ↦ hasClosedGraphOn_thriftyBoxDemand FM hB_conv hB_nn (hdem_closed i)
    have hF_price_closed : GameTheory.HasClosedGraphOn K P F_price :=
      (GameTheory.hasClosedGraphOn_argmaxOn
        continuous_priceObjective.continuousOn).comp_continuousOn
        continuous_snd.continuousOn fun _ hq ↦ hq.2
    have hF_agent_closed : GameTheory.HasClosedGraphOn K X_box F_agent :=
      GameTheory.HasClosedGraphOn.pi fun i ↦
        (hthrifty_closed i).comp_continuousOn continuous_fst.continuousOn fun _ hq ↦ hq.1
    have hF_closed : GameTheory.HasClosedGraphOn K K F :=
      hF_price_closed.prod hF_agent_closed
    have hF_sub : ∀ q ∈ K, F q ⊆ K := fun q _ ↦
      Set.prod_mono GameTheory.argmaxOn_subset
        (Set.pi_mono fun _ _ y hy ↦ boxDemand_subset_box hy.1)
    have hF_ne : ∀ q ∈ K, (F q).Nonempty := fun q hq ↦ by
      refine Set.Nonempty.prod
        (GameTheory.nonempty_argmaxOn hP_ne hP_comp
          (continuous_priceObjective.comp
            (continuous_const.prodMk continuous_id)).continuousOn) ?_
      have hi : ∀ i : A, (thriftyBoxDemand FM B_box i q.1).Nonempty := fun i ↦
        nonempty_thriftyBoxDemand FM i q.1
          (nonempty_boxDemand FM hB_comp hB_nn h0B i q.1)
          (isCompact_boxDemand FM hB_comp (hdem_closed i) hq.1)
      exact ⟨fun i ↦ (hi i).some, fun i _ ↦ (hi i).some_mem⟩
    have hF_conv : ∀ q ∈ K, Convex ℝ (F q) := fun q _ ↦ by
      refine (GameTheory.convex_argmaxOn (quasiconcaveOn_priceObjective hP_conv q.2)).prod ?_
      exact convex_pi fun i _ ↦ convex_thriftyBoxDemand FM
        (convex_boxDemand FM hB_conv hB_nn i q.1)
    obtain ⟨⟨p, x⟩, ⟨hpP, _⟩, hpF, hxF⟩ :=
      GameTheory.kakutani_fixed_point hK_ne hK_comp hK_conv hF_sub hF_ne hF_conv hF_closed
    have hx_thrifty : ∀ i, x i ∈ thriftyBoxDemand FM B_box i p := fun i ↦ hxF i trivial
    have hx_clear_le : ∀ j, ∑ i : A, x i j ≤ 1 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let excess : M → ℝ := fun j ↦ (∑ i : A, x i j) - 1
      obtain ⟨j₁, _, hj₁_max⟩ := Finset.exists_max_image Finset.univ excess
        ⟨j₀, Finset.mem_univ j₀⟩
      set m_max : ℝ := excess j₁
      have hm_pos : 0 < m_max := lt_of_lt_of_le (sub_pos.mpr hj₀) (hj₁_max j₀ (Finset.mem_univ j₀))
      let p' : M → ℝ := Pi.single j₁ B_tot
      have hp'P : p' ∈ P := ⟨fun j ↦ by
        by_cases hj : j = j₁ <;> simp [p', hj, hB_pos.le], by simp [p']⟩
      have hmax_p := hpF.2 p' hp'P
      have hobj_p' : priceObjective x p' = B_tot * m_max := by
        simp only [priceObjective, p', m_max, excess]
        rw [Finset.sum_eq_single j₁ (fun j _ hj ↦ by simp [hj])
          (fun hj ↦ absurd (Finset.mem_univ j₁) hj)]
        simp
      have hobj_le : priceObjective x p ≤ (∑ j : M, p j) * m_max := by
        rw [priceObjective, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hj₁_max j (Finset.mem_univ j)) (hpP.1 j)
      have hsum_ge : B_tot ≤ ∑ j : M, p j :=
        (mul_le_mul_iff_left₀ hm_pos).mp (le_trans (hobj_p' ▸ hmax_p) hobj_le)
      have hsum_eq : ∑ j : M, p j = B_tot := le_antisymm hpP.2 hsum_ge
      have hobj_pos : 0 < priceObjective x p :=
        lt_of_lt_of_le (mul_pos hB_pos hm_pos) (hobj_p' ▸ hmax_p)
      have hobj_nonpos : priceObjective x p ≤ 0 := by
        have hsum_x : ∑ j : M, p j * (∑ i : A, x i j) = ∑ i : A, p ⬝ᵥ x i := by
          simp_rw [dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
        have hspend : ∑ i : A, p ⬝ᵥ x i ≤ B_tot :=
          Finset.sum_le_sum fun i _ ↦ (hx_thrifty i).1.1.2
        simp only [priceObjective, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_x, hsum_eq]
        linarith
      linarith
    have hzero_le_obj : 0 ≤ priceObjective x p := by
      simpa [priceObjective] using hpF.2 0 h0P
    have hp_clear : ∀ j, 0 < p j → ∑ i : A, x i j = 1 := by
      intro j hpj
      have hterm_nonpos : ∀ k : M, p k * ((∑ i : A, x i k) - 1) ≤ 0 := fun k ↦
        mul_nonpos_of_nonneg_of_nonpos (hpP.1 k) (sub_nonpos.mpr (hx_clear_le k))
      have hsum_nonpos : priceObjective x p ≤ p j * ((∑ i : A, x i j) - 1) := by
        have hle := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ ↦ hterm_nonpos k)
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Finset.sum_const_zero] at hle
        change priceObjective x p - p j * ((∑ i : A, x i j) - 1) ≤ 0 at hle
        linarith
      have hprod0 : p j * ((∑ i : A, x i j) - 1) = 0 :=
        le_antisymm (hterm_nonpos j) (le_trans hzero_le_obj hsum_nonpos)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hpj.ne')
    have hx_le_one : ∀ i j, x i j ≤ 1 := fun i j ↦
      le_trans (Finset.single_le_sum (fun i' _ ↦ hB_nn (hx_thrifty i').1.1.1 j)
        (Finset.mem_univ i)) (hx_clear_le j)
    have hdem_full : ∀ i, x i ∈ demandSet (FM.u i) p (FM.b i) := by
      intro i
      refine ⟨hB_nn (hx_thrifty i).1.1.1, (hx_thrifty i).1.1.2, fun y hy_nn hy_b ↦ ?_⟩
      set t : ℝ := 1 / (1 + ∑ j : M, y j)
      have hsum_y_nn : 0 ≤ ∑ j : M, y j := Finset.sum_nonneg fun j _ ↦ hy_nn j
      have ht_pos : 0 < t := one_div_pos.mpr (by linarith)
      have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      let z_t : M → ℝ := (1 - t) • x i + t • y
      have hz_t_B : z_t ∈ B_box := fun j _ ↦ by
        simp only [z_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
        refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le_one)
            (hB_nn (hx_thrifty i).1.1.1 j)) (mul_nonneg ht_pos.le (hy_nn j)), ?_⟩
        have h1 : (1 - t) * x i j ≤ 1 := by
          nlinarith [hx_le_one i j, hB_nn (hx_thrifty i).1.1.1 j]
        have h2 : t * y j ≤ 1 := by
          have hyj_le : y j ≤ 1 + ∑ k : M, y k :=
            le_trans (Finset.single_le_sum (fun k _ ↦ hy_nn k) (Finset.mem_univ j))
              (by linarith)
          simpa [t, div_eq_inv_mul] using
            (div_le_one (by linarith : 0 < 1 + ∑ k : M, y k)).mpr hyj_le
        linarith
      have hz_t_b : p ⬝ᵥ z_t ≤ FM.b i := by
        simp only [z_t, dotProduct_add, dotProduct_smul, smul_eq_mul]
        nlinarith [(hx_thrifty i).1.1.2]
      have hz_t_u : FM.u i z_t ≤ FM.u i (x i) := (hx_thrifty i).1.2 z_t ⟨hz_t_B, hz_t_b⟩
      have hconc := (FM.u_util i).concaveOn.2 (hB_nn (hx_thrifty i).1.1.1) hy_nn
        (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at hconc
      have hmul : t * FM.u i y ≤ t * FM.u i (x i) := by linarith
      exact (mul_le_mul_iff_right₀ ht_pos).mp hmul
    refine ⟨x, p, ⟨hpP.1, hdem_full, hx_clear_le, hp_clear⟩, fun i y hy_dem ↦ ?_⟩
    set t : ℝ := 1 / (1 + ∑ j : M, y j)
    have hsum_y_nn : 0 ≤ ∑ j : M, y j := Finset.sum_nonneg fun j _ ↦ hy_dem.1 j
    have ht_pos : 0 < t := one_div_pos.mpr (by linarith)
    have ht_le_one : t ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    let z_t : M → ℝ := (1 - t) • x i + t • y
    have hz_t_B : z_t ∈ B_box := fun j _ ↦ by
      simp only [z_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
      refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht_le_one)
          (hB_nn (hx_thrifty i).1.1.1 j)) (mul_nonneg ht_pos.le (hy_dem.1 j)), ?_⟩
      have h1 : (1 - t) * x i j ≤ 1 := by
        nlinarith [hx_le_one i j, hB_nn (hx_thrifty i).1.1.1 j]
      have h2 : t * y j ≤ 1 := by
        have hyj_le : y j ≤ 1 + ∑ k : M, y k :=
          le_trans (Finset.single_le_sum (fun k _ ↦ hy_dem.1 k) (Finset.mem_univ j))
            (by linarith)
        simpa [t, div_eq_inv_mul] using
          (div_le_one (by linarith : 0 < 1 + ∑ k : M, y k)).mpr hyj_le
      linarith
    have hz_t_b : p ⬝ᵥ z_t ≤ FM.b i := by
      simp only [z_t, dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith [(hx_thrifty i).1.1.2, hy_dem.2.1]
    have hu_eq : FM.u i y = FM.u i (x i) :=
      le_antisymm ((hdem_full i).2.2 y hy_dem.1 hy_dem.2.1)
        (hy_dem.2.2 (x i) (hdem_full i).1 (hdem_full i).2.1)
    have hconc := (FM.u_util i).concaveOn.2 (hB_nn (hx_thrifty i).1.1.1) hy_dem.1
      (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, hu_eq] at hconc
    have hge_z_t : FM.u i (x i) ≤ FM.u i z_t := by linarith
    have hz_t_dem : z_t ∈ boxDemand FM B_box i p :=
      ⟨⟨hz_t_B, hz_t_b⟩, fun w hw ↦ le_trans ((hx_thrifty i).1.2 w hw) hge_z_t⟩
    have hthrifty_le := (hx_thrifty i).2 z_t hz_t_dem
    simp only [z_t, dotProduct_add, dotProduct_smul, smul_eq_mul] at hthrifty_le
    have hmul : t * (p ⬝ᵥ x i) ≤ t * (p ⬝ᵥ y) := by linarith
    exact (mul_le_mul_iff_right₀ ht_pos).mp hmul
  · rw [not_nonempty_iff] at hA
    exact ⟨fun i ↦ isEmptyElim i, 0,
      ⟨zero_mem_nonnegOrthant M, fun i ↦ isEmptyElim i, fun _ ↦ by simp,
        fun _ h ↦ absurd h (lt_irrefl 0)⟩, fun i ↦ isEmptyElim i⟩

/-- Continuity of utilities in Definition 2.2 (`IsUtilityFun`) is essential for thrifty
equilibrium existence: on a 2-agent, 1-good unit-budget Fisher market where agent `0` has the
boundary-discontinuous utility `x ↦ if x 0 = 0 then 0 else 1` and agent `1` has `x ↦ x 0`,
`u 0` satisfies all axioms of `IsUtilityFun` except continuity as well as
`HasSequentialDemandAttainmentPos`, `u 1` satisfies `IsUtilityFun` and
`HasSequentialDemandAttainment`, competitive equilibria exist, yet no thrifty competitive
equilibrium exists. -/
theorem exists_not_exists_isThriftyCompetitiveEquilibrium_discontinuous :
    ∃ u : Fin 2 → (Fin 1 → ℝ) → ℝ,
      u 0 0 = 0 ∧
      ConcaveOn ℝ (nonnegOrthant (Fin 1)) (u 0) ∧
      MonotoneOn (u 0) (nonnegOrthant (Fin 1)) ∧
      (∃ x ∈ nonnegOrthant (Fin 1), 0 < u 0 x) ∧
      HasSequentialDemandAttainmentPos (u 0) ∧
      ¬ ContinuousOn (u 0) (nonnegOrthant (Fin 1)) ∧
      IsUtilityFun (u 1) ∧
      HasSequentialDemandAttainment (u 1) ∧
      (∃ (x : Fin 2 → Fin 1 → ℝ) (p : Fin 1 → ℝ),
        p ∈ nonnegOrthant (Fin 1) ∧ (∀ i, x i ∈ demandSet (u i) p 1) ∧
        (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1) ∧
      ¬ ∃ (x : Fin 2 → Fin 1 → ℝ) (p : Fin 1 → ℝ),
        (p ∈ nonnegOrthant (Fin 1) ∧ (∀ i, x i ∈ demandSet (u i) p 1) ∧
          (∀ j, ∑ i, x i j ≤ 1) ∧ ∀ j, 0 < p j → ∑ i, x i j = 1) ∧
        ∀ i, ∀ z ∈ demandSet (u i) p 1, p ⬝ᵥ x i ≤ p ⬝ᵥ z := by
  let u0 : (Fin 1 → ℝ) → ℝ := fun x ↦ if x 0 = 0 then 0 else 1
  let u1 : (Fin 1 → ℝ) → ℝ := linearUtility (fun _ ↦ 1)
  let u : Fin 2 → (Fin 1 → ℝ) → ℝ := fun i ↦ if i = 0 then u0 else u1
  have hu0 : u 0 = u0 := by simp [u]
  have hu1 : u 1 = u1 := by simp [u]
  have hu0_conc : ConcaveOn ℝ (nonnegOrthant (Fin 1)) u0 := by
    refine ⟨convex_nonnegOrthant (Fin 1), fun x hx y hy a c ha hc hac ↦ ?_⟩
    simp only [u0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hsum : a * x 0 + c * y 0 = 0
    · have hax0 : a * x 0 = 0 := by nlinarith [hx 0, hy 0]
      have hcy0 : c * y 0 = 0 := by nlinarith [hx 0, hy 0]
      have h1 : a * (if x 0 = 0 then (0 : ℝ) else 1) = 0 := by
        rcases mul_eq_zero.mp hax0 with h | h <;> simp [h]
      have h2 : c * (if y 0 = 0 then (0 : ℝ) else 1) = 0 := by
        rcases mul_eq_zero.mp hcy0 with h | h <;> simp [h]
      simp [hsum, h1, h2]
    · simp only [hsum, ↓reduceIte]
      have h1 : (if x 0 = 0 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
      have h2 : (if y 0 = 0 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
      nlinarith
  have hu0_mono : MonotoneOn u0 (nonnegOrthant (Fin 1)) := by
    intro x hx y hy hxy
    simp only [u0]
    split_ifs with hx0 hy0 hy0
    · exact le_rfl
    · exact zero_le_one
    · exact absurd (le_antisymm (hy0 ▸ hxy 0) (hx 0)) hx0
    · exact le_rfl
  have hu0_att : HasSequentialDemandAttainmentPos u0 := by
    intro p hp b hb x _ val hp_lim hu_lim
    rcases eq_or_lt_of_le (hp 0) with hp0 | hp_pos
    · have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 b) := by
        simpa [dotProduct, ← hp0] using hp_lim
      exact absurd (tendsto_nhds_unique h0 tendsto_const_nhds) hb.ne'
    · have hx_lim : Tendsto (fun k ↦ x k 0) atTop (𝓝 (b / p 0)) := by
        have hmul := (show Tendsto (fun k ↦ p 0 * x k 0) atTop (𝓝 b) from by
          simpa [dotProduct] using hp_lim).const_mul (p 0)⁻¹
        simpa [inv_mul_cancel_left₀ hp_pos.ne', div_eq_inv_mul] using hmul
      have hpos_ev : ∀ᶠ k in atTop, 0 < x k 0 :=
        hx_lim.eventually (eventually_gt_nhds (div_pos hb hp_pos))
      have hu_ev : ∀ᶠ k in atTop, u0 (x k) = 1 :=
        hpos_ev.mono fun k hk ↦ by simp [u0, hk.ne']
      have hval1 : val = 1 := tendsto_nhds_unique hu_lim
        (tendsto_const_nhds.congr' (hu_ev.mono fun _ h ↦ h.symm))
      exact ⟨fun _ ↦ b / p 0, fun _ ↦ div_nonneg hb.le hp_pos.le,
        by simp [u0, hval1, (div_pos hb hp_pos).ne'],
        by simp [dotProduct, mul_div_cancel₀ _ hp_pos.ne']⟩
  have hu0_not_cont : ¬ ContinuousOn u0 (nonnegOrthant (Fin 1)) := fun hc ↦ by
    let z : ℕ → Fin 1 → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
    have hz_nn : ∀ k, z k ∈ nonnegOrthant (Fin 1) := fun k _ ↦ by dsimp [z]; positivity
    have hz_lim : Tendsto z atTop (𝓝[nonnegOrthant (Fin 1)] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pi_nhds.mpr fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat)
        (Eventually.of_forall hz_nn)
    have hu_lim : Tendsto (fun k ↦ u0 (z k)) atTop (𝓝 (u0 0)) :=
      (hc 0 (zero_mem_nonnegOrthant (Fin 1))).tendsto.comp hz_lim
    have hu_one : ∀ k, u0 (z k) = 1 := fun k ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by dsimp [z]; positivity)
    have h10 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) (hu_lim.congr hu_one)
    simp only [u0, Pi.zero_apply, ↓reduceIte] at h10
    norm_num at h10
  refine ⟨u, by simp [hu0, u0], hu0.symm ▸ hu0_conc, hu0.symm ▸ hu0_mono,
    hu0.symm ▸ ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [u0]⟩,
    hu0.symm ▸ hu0_att, hu0.symm ▸ hu0_not_cont,
    hu1.symm ▸ isUtilityFun_linearUtility (fun _ ↦ zero_le_one) ⟨0, zero_lt_one⟩,
    hu1.symm ▸ hasSequentialDemandAttainment_linearUtility (fun _ ↦ zero_lt_one),
    ⟨fun _ _ ↦ 1 / 2, fun _ ↦ 2, fun _ ↦ by norm_num, fun i ↦ ?_, fun _ ↦ by simp,
      fun _ _ ↦ by simp⟩, ?_⟩
  · have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hi with rfl | rfl
    · rw [hu0]; refine ⟨fun _ ↦ by norm_num, by simp [dotProduct], fun y _ _ ↦ ?_⟩
      change u0 y ≤ u0 (fun _ ↦ 1 / 2)
      simp only [u0]; split_ifs <;> norm_num at *
    · rw [hu1]; refine ⟨fun _ ↦ by norm_num, by simp [dotProduct], fun y _ hyb ↦ ?_⟩
      simp only [dotProduct, Fin.sum_univ_one] at hyb
      change u1 y ≤ u1 (fun _ ↦ 1 / 2)
      simp only [u1, linearUtility_apply, dotProduct, Fin.sum_univ_one, one_mul]
      change 2 * y 0 ≤ 1 at hyb; linarith
  · rintro ⟨x, p, ⟨hp_nn, hx_dem, _, _⟩, hx_thrifty⟩
    have hp0_pos : 0 < p 0 := by
      rcases eq_or_lt_of_le (hp_nn 0) with hp0 | hp_pos
      · have hy := (hx_dem 1).2.2 (fun _ ↦ x 1 0 + 1)
          (fun _ ↦ by linarith [(hx_dem 1).1 0])
          (by simp [dotProduct, ← hp0])
        rw [hu1] at hy
        simp only [u1, linearUtility_apply, dotProduct, Fin.sum_univ_one, one_mul] at hy
        linarith
      · exact hp_pos
    have hx0_pos : 0 < x 0 0 := by
      have hz_dem := (hx_dem 0).2.2 (fun _ ↦ 1 / p 0)
        (fun _ ↦ div_nonneg zero_le_one hp0_pos.le)
        (by simp only [dotProduct, Fin.sum_univ_one]; rw [mul_one_div_cancel hp0_pos.ne'])
      rw [hu0] at hz_dem
      simp only [u0, (div_pos zero_lt_one hp0_pos).ne', ↓reduceIte] at hz_dem
      have hne0 : x 0 0 ≠ 0 := fun h0 ↦ by simp only [h0, ↓reduceIte] at hz_dem; linarith
      exact lt_of_le_of_ne ((hx_dem 0).1 0) hne0.symm
    let z : Fin 1 → ℝ := fun _ ↦ x 0 0 / 2
    have hz_dem : z ∈ demandSet (u 0) p 1 := by
      rw [hu0]
      refine ⟨fun _ ↦ by dsimp only [z]; positivity, ?_, fun y _ _ ↦ ?_⟩
      · have hb := (hx_dem 0).2.1
        simp only [z, dotProduct, Fin.sum_univ_one] at hb ⊢; nlinarith
      · simp only [u0, z, (half_pos hx0_pos).ne', ↓reduceIte]; split_ifs <;> norm_num
    have hthr := hx_thrifty 0 z hz_dem
    simp only [z, dotProduct, Fin.sum_univ_one] at hthr
    nlinarith

end ThriftyExistence

/-! ### 2. Utility classes and Figure 1 containment relationships (`fig:containment`) -/

section FigContainment

/-- Bounded linear utility function `x ↦ ∑ j, min (v j * x j) (cap j)` with valuations `v` and
utility caps `cap`. -/
def boundedLinearUtility {M : Type*} [Fintype M] (v cap : M → ℝ) (x : M → ℝ) : ℝ :=
  ∑ j : M, min (v j * x j) (cap j)

theorem boundedLinearUtility_def {M : Type*} [Fintype M] (v cap : M → ℝ) (x : M → ℝ) :
    boundedLinearUtility v cap x = ∑ j : M, min (v j * x j) (cap j) :=
  rfl

@[simp]
theorem boundedLinearUtility_apply {M : Type*} [Fintype M] (v cap : M → ℝ) (x : M → ℝ) :
    boundedLinearUtility v cap x = ∑ j : M, min (v j * x j) (cap j) :=
  rfl

/-- A utility function satisfies weak gross substitutes (WGS) if raising prices from strictly
positive `p` to `p' ≥ p` allows selecting a Marshallian demand bundle `x' ≥ x` on all coordinates
whose price did not change. -/
def IsWeakGrossSubstitutes {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) : Prop :=
  ∀ b > 0, ∀ p ∈ nonnegOrthant M, (∀ k, 0 < p k) → ∀ p' ∈ nonnegOrthant M, p ≤ p' →
    ∀ x ∈ demandSet u p b, ∃ x' ∈ demandSet u p' b, ∀ j, p j = p' j → x j ≤ x' j

theorem isWeakGrossSubstitutes_def {M : Type*} [Fintype M] (u : (M → ℝ) → ℝ) :
    IsWeakGrossSubstitutes u =
      (∀ b > 0, ∀ p ∈ nonnegOrthant M, (∀ k, 0 < p k) → ∀ p' ∈ nonnegOrthant M, p ≤ p' →
        ∀ x ∈ demandSet u p b, ∃ x' ∈ demandSet u p' b, ∀ j, p j = p' j → x j ≤ x' j) :=
  rfl

theorem isWeakGrossSubstitutes_iff {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} :
    IsWeakGrossSubstitutes u ↔
      ∀ b > 0, ∀ p ∈ nonnegOrthant M, (∀ k, 0 < p k) → ∀ p' ∈ nonnegOrthant M, p ≤ p' →
        ∀ x ∈ demandSet u p b, ∃ x' ∈ demandSet u p' b, ∀ j, p j = p' j → x j ≤ x' j :=
  Iff.rfl

/-- A utility function is positively homogeneous of degree one on `nonnegOrthant M` if
`u (α • x) = α * u x` for all `x ∈ nonnegOrthant M` and `α > 0`. -/
def IsPositivelyHomogeneous {M : Type*} (u : (M → ℝ) → ℝ) : Prop :=
  ∀ x ∈ nonnegOrthant M, ∀ α : ℝ, 0 < α → u (α • x) = α * u x

theorem isPositivelyHomogeneous_def {M : Type*} (u : (M → ℝ) → ℝ) :
    IsPositivelyHomogeneous u =
      (∀ x ∈ nonnegOrthant M, ∀ α : ℝ, 0 < α → u (α • x) = α * u x) :=
  rfl

@[simp, grind =]
theorem isPositivelyHomogeneous_iff {M : Type*} {u : (M → ℝ) → ℝ} :
    IsPositivelyHomogeneous u ↔
      ∀ x ∈ nonnegOrthant M, ∀ α : ℝ, 0 < α → u (α • x) = α * u x :=
  Iff.rfl

/-- Every `Σ`-Gale-substitutes utility is Gale-substitutes (`fig:containment`). -/
theorem IsSigmaGaleSubstitutes.to_isGaleSubstitutes {M : Type*} [Fintype M]
    {u : (M → ℝ) → ℝ} (h : IsSigmaGaleSubstitutes u) : IsGaleSubstitutes u :=
  h.1

/-- Bounded linear utilities with nonnegative weights/caps and a positive-weight positive-cap good
satisfy `IsUtilityFun`. -/
theorem isUtilityFun_boundedLinearUtility {M : Type*} [Fintype M] {v cap : M → ℝ}
    (hv : v ∈ nonnegOrthant M) (hcap : cap ∈ nonnegOrthant M)
    (hpos : ∃ j, 0 < v j ∧ 0 < cap j) :
    IsUtilityFun (boundedLinearUtility v cap) := by
  classical
  refine isUtilityFun_of_separable (v := fun j t ↦ min (v j * t) (cap j))
    (fun j ↦ by simp [hcap j]) (fun j ↦ ⟨convex_Ici 0, fun x _ y _ a c ha hc hac ↦ by
      simp only [smul_eq_mul]
      refine le_min ?_ ?_
      · have hx1 := mul_le_mul_of_nonneg_left (min_le_left (v j * x) (cap j)) ha
        have hy1 := mul_le_mul_of_nonneg_left (min_le_left (v j * y) (cap j)) hc
        have hid : a * (v j * x) + c * (v j * y) = v j * (a * x + c * y) := by ring
        linarith
      · have hx2 := mul_le_mul_of_nonneg_left (min_le_right (v j * x) (cap j)) ha
        have hy2 := mul_le_mul_of_nonneg_left (min_le_right (v j * y) (cap j)) hc
        have hid : a * cap j + c * cap j = cap j := by rw [← add_mul, hac, one_mul]
        linarith⟩)
    (fun j ↦ ((continuous_const.mul continuous_id).min continuous_const).continuousOn)
    (fun j x _ y _ hxy ↦ min_le_min_right (cap j) (mul_le_mul_of_nonneg_left hxy (hv j))) ?_
  obtain ⟨j₀, hv₀, hcap₀⟩ := hpos
  let x₀ : M → ℝ := Pi.single j₀ 1
  refine ⟨x₀, fun j ↦ by by_cases hj : j = j₀ <;> simp [x₀, hj], ?_⟩
  refine Finset.sum_pos' (fun j _ ↦ le_min (mul_nonneg (hv j)
      (by by_cases hj : j = j₀ <;> simp [x₀, hj])) (hcap j))
    ⟨j₀, Finset.mem_univ j₀, lt_min (by simp [x₀, hv₀]) hcap₀⟩

/-- Bounded linear utilities are separable. -/
theorem isSeparableUtility_boundedLinearUtility {M : Type*} [Fintype M] (v cap : M → ℝ) :
    IsSeparableUtility (boundedLinearUtility v cap) :=
  ⟨fun j t ↦ min (v j * t) (cap j), fun _ _ ↦ rfl⟩

/-- On `nonnegOrthant M`, any bounded linear utility coincides with a single-segment SPLC
utility. -/
theorem boundedLinearUtility_eq_splcUtility {M : Type*} [Fintype M] {v cap : M → ℝ}
    (hv : v ∈ nonnegOrthant M) (hcap : cap ∈ nonnegOrthant M)
    {x : M → ℝ} (hx : x ∈ nonnegOrthant M) :
    boundedLinearUtility v cap x =
      splcUtility (fun j (_ : Unit) ↦ if 0 < v j then cap j / v j else 0)
        (fun j (_ : Unit) ↦ v j) x := by
  let segLen : M → Unit → ℝ := fun j _ ↦ if 0 < v j then cap j / v j else 0
  let segRate : M → Unit → ℝ := fun j _ ↦ v j
  have hterm : ∀ j, min (v j * x j) (cap j) =
      v j * min (x j) (segLen j ()) := fun j ↦ by
    by_cases hj : 0 < v j
    · simp only [segLen, hj, ↓reduceIte, mul_min_of_nonneg _ _ hj.le, mul_div_cancel₀ _ hj.ne']
    · have hvj : v j = 0 := le_antisymm (not_lt.mp hj) (hv j)
      simp [hvj, hcap j]
  change boundedLinearUtility v cap x = splcUtility segLen segRate x
  rw [splcUtility_def]
  refine le_antisymm (le_csSup ⟨∑ j : M, v j * segLen j (), by
      rintro _ ⟨z, hz, _, rfl⟩
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa [segRate] using mul_le_mul_of_nonneg_left (hz j ()).2 (hv j)⟩ ?_) ?_
  · refine ⟨fun j _ ↦ min (x j) (segLen j ()), fun j _ ↦ ⟨le_min (hx j) ?_, min_le_right _ _⟩,
      fun j ↦ by simp only [Fintype.sum_unique, min_le_left], ?_⟩
    · dsimp only [segLen]; split_ifs with hj
      · exact div_nonneg (hcap j) hj.le
      · exact le_rfl
    · simp only [Fintype.sum_unique, boundedLinearUtility_apply, segRate]
      exact (Finset.sum_congr rfl fun j _ ↦ hterm j).symm
  · refine csSup_le ⟨0, 0, fun j _ ↦ ⟨le_rfl, by
        dsimp only [segLen]; split_ifs with hj
        · exact div_nonneg (hcap j) hj.le
        · exact le_rfl⟩, fun j ↦ by simp [hx j], by simp⟩ ?_
    rintro _ ⟨z, hz, hzx, rfl⟩
    simp only [Fintype.sum_unique, boundedLinearUtility_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hterm j]
    refine mul_le_mul_of_nonneg_left (le_min ?_ (hz j ()).2) (hv j)
    exact le_trans (Finset.single_le_sum (fun k _ ↦ (hz j k).1) (Finset.mem_univ ())) (hzx j)

/-- Bounded linear utilities are generalized network utilities. -/
theorem isGeneralizedNetworkUtility_boundedLinearUtility {M : Type*} [Fintype M]
    {v cap : M → ℝ} (hv : v ∈ nonnegOrthant M) (hcap : cap ∈ nonnegOrthant M)
    (hpos : ∃ j, 0 < v j ∧ 0 < cap j) :
    IsGeneralizedNetworkUtility (boundedLinearUtility v cap) := by
  obtain ⟨j₀, hv₀, hcap₀⟩ := hpos
  let segLen : M → Unit → ℝ := fun j _ ↦ if 0 < v j then cap j / v j else 0
  have hlen : ∀ j k, 0 ≤ segLen j k := fun j _ ↦ by
    dsimp only [segLen]; split_ifs with hj
    · exact div_nonneg (hcap j) hj.le
    · exact le_rfl
  have hsplc := splcUtility_isGeneralizedNetworkUtility segLen (fun j _ ↦ v j) hlen
    (fun j _ ↦ hv j) ⟨j₀, (), by simp [segLen, hv₀, div_pos hcap₀ hv₀], hv₀⟩
  exact hsplc.of_eq_on fun _ hx ↦ boundedLinearUtility_eq_splcUtility hv hcap hx

/-- Bounded linear utilities satisfy extended sequential demand attainment. -/
theorem hasSequentialDemandAttainment_boundedLinearUtility {M : Type*} [Fintype M]
    {v cap : M → ℝ} (hv : v ∈ nonnegOrthant M) (hcap : cap ∈ nonnegOrthant M)
    (hpos : ∃ j, 0 < v j ∧ 0 < cap j) :
    HasSequentialDemandAttainment (boundedLinearUtility v cap) :=
  hasSequentialDemandAttainment_of_isGeneralizedNetworkUtility
    (isGeneralizedNetworkUtility_boundedLinearUtility hv hcap hpos)

/-- Every bounded linear utility is `Σ`-Gale-substitutes (hence Gale-substitutes;
`fig:containment`). -/
theorem isSigmaGaleSubstitutes_boundedLinearUtility {M : Type*} [Fintype M]
    {v cap : M → ℝ} (hv : v ∈ nonnegOrthant M) (hcap : cap ∈ nonnegOrthant M)
    (hpos : ∃ j, 0 < v j ∧ 0 < cap j) :
    IsSigmaGaleSubstitutes (boundedLinearUtility v cap) :=
  @isSigmaGaleSubstitutes_of_isSeparableUtility M _ (boundedLinearUtility v cap)
    (isUtilityFun_boundedLinearUtility hv hcap hpos)
    (isSeparableUtility_boundedLinearUtility v cap)
    (hasSequentialDemandAttainment_boundedLinearUtility hv hcap hpos)

/-- Linear utilities are positively homogeneous of degree one on `nonnegOrthant M`. -/
theorem isPositivelyHomogeneous_linearUtility {M : Type*} [Fintype M] (c : M → ℝ) :
    IsPositivelyHomogeneous (linearUtility c) := fun x _ α _ ↦ by
  simp [linearUtility_apply, dotProduct_smul, smul_eq_mul]

/-- Linear utilities with nonnegative weights satisfy weak gross substitutes (`fig:containment`). -/
theorem isWeakGrossSubstitutes_linearUtility {M : Type*} [Fintype M] {c : M → ℝ}
    (hc : c ∈ nonnegOrthant M) :
    IsWeakGrossSubstitutes (linearUtility c) := by
  classical
  intro b hb p _ hp_pos p' _ hpp' x hx
  by_cases hM : Nonempty M
  · by_cases hc0 : ∀ k : M, c k = 0
    · let z : M → ℝ := fun j ↦ if p j = p' j then x j else 0
      have hz_nn : z ∈ nonnegOrthant M := fun j ↦ by
        dsimp only [z]; split_ifs <;> [exact hx.1 j; exact le_rfl]
      have hz_b : p' ⬝ᵥ z ≤ b := by
        have hle : p' ⬝ᵥ z ≤ p ⬝ᵥ x := Finset.sum_le_sum fun j _ ↦ by
          dsimp only [z]; split_ifs with hj
          · exact (hj ▸ le_rfl : p' j * x j ≤ p j * x j)
          · rw [mul_zero]
            exact mul_nonneg (hp_pos j).le (hx.1 j)
        exact le_trans hle hx.2.1
      refine ⟨z, ⟨hz_nn, hz_b, fun y _ _ ↦ by
        simp [linearUtility_apply, dotProduct, hc0]⟩, fun j hj ↦ by simp [z, hj]⟩
    · push Not at hc0
      obtain ⟨m₀, hm₀⟩ := hc0
      have hm₀_pos : 0 < c m₀ := lt_of_le_of_ne (hc m₀) (Ne.symm hm₀)
      let ratio' : M → ℝ := fun j ↦ c j / p' j
      obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ ratio' Finset.univ_nonempty
      have hp'j₀_pos : 0 < p' j₀ := lt_of_lt_of_le (hp_pos j₀) (hpp' j₀)
      have hrat_pos : 0 < ratio' j₀ := by
        have hp'm₀_pos : 0 < p' m₀ := lt_of_lt_of_le (hp_pos m₀) (hpp' m₀)
        exact lt_of_lt_of_le (div_pos hm₀_pos hp'm₀_pos) (hj₀_max m₀ (Finset.mem_univ m₀))
      let x' : M → ℝ := Pi.single j₀ (b / p' j₀)
      have hx'_nn : x' ∈ nonnegOrthant M := fun j ↦ by
        by_cases hj : j = j₀ <;> simp [x', hj, div_nonneg hb.le hp'j₀_pos.le]
      have hx'_b : p' ⬝ᵥ x' ≤ b := by
        simp [x', dotProduct_single, mul_div_cancel₀ _ hp'j₀_pos.ne']
      have hle_single : ∀ y ∈ nonnegOrthant M, p' ⬝ᵥ y ≤ b →
          linearUtility c y ≤ linearUtility c x' := by
        intro y hy_nn hy_b
        have hsum_le : ∑ j : M, c j * y j ≤ ∑ j : M, (c j₀ / p' j₀) * (p' j * y j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hp'j_pos : 0 < p' j := lt_of_lt_of_le (hp_pos j) (hpp' j)
          have hrat := hj₀_max j (Finset.mem_univ j)
          dsimp only [ratio'] at hrat
          have hmul := mul_le_mul_of_nonneg_right hrat (mul_nonneg hp'j_pos.le (hy_nn j))
          have heq1 : (c j / p' j) * (p' j * y j) = c j * y j := by
            field_simp [hp'j_pos.ne']
          have heq2 : ratio' j₀ * (p' j * y j) = (c j₀ / p' j₀) * (p' j * y j) := rfl
          linarith
        calc linearUtility c y = ∑ j : M, c j * y j := rfl
          _ ≤ (c j₀ / p' j₀) * (p' ⬝ᵥ y) := by
              simpa [dotProduct, Finset.mul_sum] using hsum_le
          _ ≤ (c j₀ / p' j₀) * b :=
              mul_le_mul_of_nonneg_left hy_b hrat_pos.le
          _ = linearUtility c x' := by
              simp [linearUtility_apply, x', dotProduct_single]; ring
      have hx'_dem : x' ∈ demandSet (linearUtility c) p' b := ⟨hx'_nn, hx'_b, hle_single⟩
      by_cases hpos_same : ∃ j, p j = p' j ∧ 0 < x j
      · have hopt_x : ∀ k, 0 < x k → ∀ m, c m / p m ≤ c k / p k := fun k hxk m ↦ by
          by_contra hlt; push Not at hlt
          let δ : ℝ := (p k * x k) / p m
          have hδ_pos : 0 < δ := div_pos (mul_pos (hp_pos k) hxk) (hp_pos m)
          let y : M → ℝ := fun j ↦ (if j = k then 0 else x j) + (if j = m then δ else 0)
          have hy_nn : y ∈ nonnegOrthant M := fun j ↦ by
            dsimp only [y]; split_ifs <;> positivity [hx.1 j, hδ_pos.le]
          have hy_b : p ⬝ᵥ y ≤ b := by
            have hdot : p ⬝ᵥ y = p ⬝ᵥ x := by
              simp only [y, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
              have hs1 : ∑ j : M, (if j = k then 0 else p j * x j) =
                  (∑ j : M, p j * x j) - p k * x k := by
                have hs : ∑ j : M, (if j = k then (0 : ℝ) else p j * x j) =
                    ∑ j : M, (p j * x j - if j = k then p j * x j else 0) :=
                  Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
                rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq']
                simp
              have hs2 : ∑ j : M, (if j = m then p j * δ else 0) = p m * δ := by
                rw [Finset.sum_ite_eq']; simp
              rw [hs1, hs2,
                show p m * δ = p k * x k by simp [δ, mul_div_cancel₀ _ (hp_pos m).ne']]
              ring
            exact hdot ▸ hx.2.1
          have hy_gt : linearUtility c x < linearUtility c y := by
            simp only [linearUtility_apply, y, dotProduct, mul_add, Finset.sum_add_distrib, mul_ite,
              mul_zero]
            have hs1 : ∑ j : M, (if j = k then 0 else c j * x j) =
                (∑ j : M, c j * x j) - c k * x k := by
              have hs : ∑ j : M, (if j = k then (0 : ℝ) else c j * x j) =
                  ∑ j : M, (c j * x j - if j = k then c j * x j else 0) :=
                Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
              rw [hs, Finset.sum_sub_distrib, Finset.sum_ite_eq']
              simp
            have hs2 : ∑ j : M, (if j = m then c j * δ else 0) = c m * δ := by
              rw [Finset.sum_ite_eq']; simp
            rw [hs1, hs2]
            have hcm : c k * x k < c m * δ := by
              have h1 := mul_lt_mul_of_pos_right hlt (mul_pos (hp_pos k) hxk)
              have h2 : (c k / p k) * (p k * x k) = c k * x k := by
                field_simp [(hp_pos k).ne']
              have h3 : (c m / p m) * (p k * x k) = c m * δ := by simp [δ]; ring
              linarith
            linarith
          exact absurd (hx.2.2 y hy_nn hy_b) (not_le_of_gt hy_gt)
        let R : ℝ := ∑ k : M, if p k = p' k then p' k * x k else 0
        have hR_le : R ≤ b := by
          refine le_trans (Finset.sum_le_sum fun k _ ↦ ?_) hx.2.1
          split_ifs with hk
          · exact (hk ▸ le_rfl : p' k * x k ≤ p k * x k)
          · exact mul_nonneg (hp_pos k).le (hx.1 k)
        let δ : ℝ := (b - R) / p' j₀
        have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hR_le) hp'j₀_pos.le
        let z' : M → ℝ := (fun j ↦ if p j = p' j then x j else 0) + Pi.single j₀ δ
        have hz'_nn : z' ∈ nonnegOrthant M := fun j ↦ by
          have h1 : 0 ≤ (if p j = p' j then x j else 0) := by
            split_ifs <;> [exact hx.1 j; exact le_rfl]
          have h2 : 0 ≤ (Pi.single j₀ δ : M → ℝ) j := by
            by_cases hj : j = j₀ <;> simp [hj, hδ_nn]
          exact add_nonneg h1 h2
        have hz'_b : p' ⬝ᵥ z' ≤ b := by
          have hdot : p' ⬝ᵥ z' = R + p' j₀ * δ := by
            simp only [z', dotProduct_add, dotProduct_single]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [mul_ite, mul_zero]
          rw [hdot, show p' j₀ * δ = b - R by simp [δ, mul_div_cancel₀ _ hp'j₀_pos.ne']]
          linarith
        have hratio_eq : ∀ j, p j = p' j → 0 < x j → c j / p' j = ratio' j₀ := by
          intro j hj_eq hj_pos
          refine le_antisymm (hj₀_max j (Finset.mem_univ j)) ?_
          have hj₀_le := hopt_x j hj_pos j₀
          have hrat_le : c j₀ / p' j₀ ≤ c j₀ / p j₀ :=
            div_le_div_of_nonneg_left (hc j₀) (hp_pos j₀) (hpp' j₀)
          rw [hj_eq] at hj₀_le
          exact le_trans hrat_le hj₀_le
        have hz'_u : linearUtility c z' = linearUtility c x' := by
          have hsum_same : (∑ j : M, if p j = p' j then c j * x j else 0) = ratio' j₀ * R := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs with hj
            · rcases eq_or_lt_of_le (hx.1 j) with hx0 | hx_pos
              · simp [← hx0]
              · have hrat := hratio_eq j hj hx_pos
                have hp'j_pos : 0 < p' j := lt_of_lt_of_le (hp_pos j) (hpp' j)
                have hcj : c j = ratio' j₀ * p' j := (div_eq_iff hp'j_pos.ne').mp hrat
                rw [hcj]; ring
            · simp
          have hdot_c : linearUtility c z' =
              (∑ j : M, if p j = p' j then c j * x j else 0) + c j₀ * δ := by
            simp only [linearUtility_apply, z', dotProduct_add, dotProduct_single]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [mul_ite, mul_zero]
          have hcj₀_mul : c j₀ * δ = ratio' j₀ * (b - R) := by
            dsimp only [δ, ratio']; ring
          rw [hdot_c, hsum_same, hcj₀_mul]
          calc ratio' j₀ * R + ratio' j₀ * (b - R) = ratio' j₀ * b := by ring
            _ = linearUtility c x' := by
                simp only [linearUtility_apply, x', dotProduct_single, ratio']; ring
        refine ⟨z', ⟨hz'_nn, hz'_b, fun y hy_nn hy_b ↦
          (hle_single y hy_nn hy_b).trans_eq hz'_u.symm⟩, fun j hj ↦ ?_⟩
        simp only [z', Pi.add_apply, hj, ↓reduceIte]
        have h2 : 0 ≤ (Pi.single j₀ δ : M → ℝ) j := by
          by_cases hj' : j = j₀ <;> simp [hj', hδ_nn]
        linarith
      · push Not at hpos_same
        refine ⟨x', hx'_dem, fun j hj ↦ ?_⟩
        have hx0 : x j = 0 := le_antisymm (hpos_same j hj) (hx.1 j)
        exact hx0 ▸ hx'_nn j
  · rw [not_nonempty_iff] at hM
    exact ⟨x, ⟨hx.1, by simp [dotProduct, hb.le],
        fun y _ _ ↦ by simp [linearUtility_apply, dotProduct]⟩,
      fun j ↦ isEmptyElim j⟩

/-- Linear utilities with strictly positive weights are `Σ`-Gale-substitutes. -/
theorem isSigmaGaleSubstitutes_linearUtility {M : Type*} [Fintype M] [Nonempty M] {c : M → ℝ}
    (hc : ∀ j, 0 < c j) : IsSigmaGaleSubstitutes (linearUtility c) :=
  @isSigmaGaleSubstitutes_of_isSeparableUtility M _ (linearUtility c)
    (isUtilityFun_linearUtility (fun j ↦ (hc j).le) ⟨Classical.arbitrary M, hc _⟩)
    ⟨fun j t ↦ c j * t, fun _ _ ↦ rfl⟩
    (hasSequentialDemandAttainment_linearUtility hc)

/-- Explicit bounded linear utility on `Fin 2 → ℝ` that is `Σ`-Gale-substitutes (and hence
Gale-substitutes) yet fails both weak gross substitutes and positive homogeneity
(`fig:containment`). -/
theorem boundedLinear_isSigmaGaleSubstitutes_not_wgs_not_homogeneous :
    ∃ v cap : Fin 2 → ℝ, v ∈ nonnegOrthant (Fin 2) ∧ cap ∈ nonnegOrthant (Fin 2) ∧
      (∃ j, 0 < v j ∧ 0 < cap j) ∧
      IsUtilityFun (boundedLinearUtility v cap) ∧
      IsSigmaGaleSubstitutes (boundedLinearUtility v cap) ∧
      ¬ IsWeakGrossSubstitutes (boundedLinearUtility v cap) ∧
      ¬ IsPositivelyHomogeneous (boundedLinearUtility v cap) := by
  let v : Fin 2 → ℝ := fun _ ↦ 1
  let cap : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 / 5 else 10
  let u := boundedLinearUtility v cap
  have hv : v ∈ nonnegOrthant (Fin 2) := fun _ ↦ zero_le_one
  have hcap : cap ∈ nonnegOrthant (Fin 2) := fun j ↦ by
    fin_cases j <;> dsimp only [cap] <;> split_ifs <;> norm_num
  have hpos : ∃ j, 0 < v j ∧ 0 < cap j := ⟨0, zero_lt_one, by simp [cap]⟩
  have hu_eq : ∀ x : Fin 2 → ℝ, u x = min (x 0) (2 / 5) + min (x 1) 10 := fun x ↦ by
    simp [u, boundedLinearUtility_apply, v, cap, Fin.sum_univ_two]
  have hnot_wgs : ¬ IsWeakGrossSubstitutes u := by
    intro hwgs
    let p : Fin 2 → ℝ := fun j ↦ if j = 0 then 4 / 5 else 1
    let p' : Fin 2 → ℝ := fun j ↦ if j = 0 then 9 / 10 else 1
    let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 / 5 else 17 / 25
    let x' : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 / 5 else 16 / 25
    have hx_sep : x ∈ demandSet sepNotWGSUtility p 1 := by
      rw [demandSet_sepNotWGSUtility_p]; rfl
    have hx_dem : x ∈ demandSet u p 1 := by
      refine ⟨hx_sep.1, hx_sep.2.1, fun y hy_nn hy_b ↦ ?_⟩
      have hle_sep : u y ≤ sepNotWGSUtility y := by
        rw [hu_eq, sepNotWGSUtility_apply]
        linarith [min_le_left (y 1) 10]
      have hx_u : u x = sepNotWGSUtility x := by
        rw [hu_eq, sepNotWGSUtility_apply]
        congr 1
        exact min_eq_left (by simp [x]; norm_num)
      exact le_trans hle_sep ((hx_sep.2.2 y hy_nn hy_b).trans_eq hx_u.symm)
    obtain ⟨y', hy'_dem, hy'_ge⟩ := hwgs 1 zero_lt_one p
      (fun j ↦ by dsimp only [p]; split_ifs <;> norm_num)
      (fun j ↦ by dsimp only [p]; split_ifs <;> norm_num)
      p' (fun j ↦ by dsimp only [p']; split_ifs <;> norm_num)
      (fun j ↦ by dsimp only [p, p']; split_ifs <;> norm_num) x hx_dem
    have hx'_sep : x' ∈ demandSet sepNotWGSUtility p' 1 := by
      rw [demandSet_sepNotWGSUtility_p']; rfl
    have hy'1_le : y' 1 ≤ 1 := by
      have hdot := hy'_dem.2.1
      simp only [p', dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
        one_mul] at hdot
      linarith [hy'_dem.1 0]
    have hy'_u : u y' = sepNotWGSUtility y' := by
      rw [hu_eq, sepNotWGSUtility_apply]
      congr 1
      exact min_eq_left (by linarith)
    have hx'_u : u x' = sepNotWGSUtility x' := by
      rw [hu_eq, sepNotWGSUtility_apply]
      congr 1
      exact min_eq_left (by simp [x']; norm_num)
    have hy'_sep : y' ∈ demandSet sepNotWGSUtility p' 1 :=
      ⟨hy'_dem.1, hy'_dem.2.1, fun z hz_nn hz_b ↦ by
        have hle_sep : u z ≤ sepNotWGSUtility z := by
          rw [hu_eq, sepNotWGSUtility_apply]; linarith [min_le_left (z 1) 10]
        rcases le_or_gt (z 1) 10 with hz10 | hz10
        · have hz_u : u z = sepNotWGSUtility z := by
            rw [hu_eq, sepNotWGSUtility_apply]
            congr 1
            exact min_eq_left hz10
          exact hz_u ▸ hy'_u ▸ hy'_dem.2.2 z hz_nn hz_b
        · have hz_b' : p' ⬝ᵥ z ≤ 1 := hz_b
          simp only [p', dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
            one_mul] at hz_b'
          linarith [hz_nn 0]⟩
    rw [demandSet_sepNotWGSUtility_p', Set.mem_singleton_iff] at hy'_sep
    have h1 := hy'_ge 1 rfl
    rw [hy'_sep] at h1
    simp only [x, Fin.reduceEq, ↓reduceIte] at h1
    norm_num at h1
  have hnot_hom : ¬ IsPositivelyHomogeneous u := by
    intro hhom
    have h := hhom (fun _ ↦ 1) (fun _ ↦ zero_le_one) 2 zero_lt_two
    simp only [hu_eq, Pi.smul_apply, smul_eq_mul, mul_one] at h
    norm_num at h
  exact ⟨v, cap, hv, hcap, hpos, isUtilityFun_boundedLinearUtility hv hcap hpos,
    isSigmaGaleSubstitutes_boundedLinearUtility hv hcap hpos, hnot_wgs, hnot_hom⟩

/-- Standard 2-good Leontief utility `x ↦ min (x 0) (x 1)`. -/
def leontiefUtility2 (x : Fin 2 → ℝ) : ℝ := min (x 0) (x 1)

theorem leontiefUtility2_def (x : Fin 2 → ℝ) :
    leontiefUtility2 x = min (x 0) (x 1) := rfl

@[simp, grind =]
theorem leontiefUtility2_apply (x : Fin 2 → ℝ) :
    leontiefUtility2 x = min (x 0) (x 1) := rfl

/-- `leontiefUtility2` satisfies `IsUtilityFun`. -/
theorem isUtilityFun_leontiefUtility2 : IsUtilityFun leontiefUtility2 where
  map_zero := by simp [leontiefUtility2]
  concaveOn := ⟨convex_nonnegOrthant (Fin 2), fun x _ y _ a c ha hc _ ↦ by
    simp only [leontiefUtility2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_min
      (by nlinarith [min_le_left (x 0) (x 1), min_le_left (y 0) (y 1)])
      (by nlinarith [min_le_right (x 0) (x 1), min_le_right (y 0) (y 1)])⟩
  continuousOn := ((continuous_apply 0).min (continuous_apply 1)).continuousOn
  monotoneOn := fun _ _ _ _ hxy ↦ min_le_min (hxy 0) (hxy 1)
  exists_pos := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [leontiefUtility2]⟩

/-- `leontiefUtility2` is positively homogeneous of degree one (`fig:containment`). -/
theorem isPositivelyHomogeneous_leontiefUtility2 :
    IsPositivelyHomogeneous leontiefUtility2 := fun x _ α hα ↦ by
  simp only [leontiefUtility2_apply, Pi.smul_apply, smul_eq_mul]
  exact (mul_min_of_nonneg (x 0) (x 1) hα.le).symm

/-- `leontiefUtility2` violates both weak gross substitutes and Gale-substitutes, witnessing the
purely homogeneous region of `fig:containment`. -/
theorem leontiefUtility2_homogeneous_not_wgs_not_gale :
    IsUtilityFun leontiefUtility2 ∧ IsPositivelyHomogeneous leontiefUtility2 ∧
      ¬ IsWeakGrossSubstitutes leontiefUtility2 ∧ ¬ IsGaleSubstitutes leontiefUtility2 := by
  have hnot_wgs : ¬ IsWeakGrossSubstitutes leontiefUtility2 := by
    intro hwgs
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let p' : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 1
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hx_dem : x ∈ demandSet leontiefUtility2 p 1 := by
      refine ⟨fun _ ↦ by norm_num, by simp [p, x, dotProduct], fun y _ hyb ↦ ?_⟩
      simp only [p, dotProduct, Fin.sum_univ_two, one_mul] at hyb
      simp only [leontiefUtility2_apply, x, min_self]
      linarith [min_le_left (y 0) (y 1), min_le_right (y 0) (y 1)]
    obtain ⟨x', hx'_dem, hx'_ge⟩ := hwgs 1 zero_lt_one p (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_lt_one) p' (fun j ↦ by dsimp only [p']; split_ifs <;> norm_num)
      (fun j ↦ by dsimp only [p, p']; split_ifs <;> norm_num) x hx_dem
    have h1 := hx'_ge 1 rfl
    have hx'b := hx'_dem.2.1
    simp only [p', dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      one_mul] at hx'b
    have hx'u : leontiefUtility2 x' ≤ 1 / 4 := by
      simp only [leontiefUtility2_apply]
      have hx0 : x' 0 ≤ 1 / 4 := by
        simp only [x] at h1
        linarith
      exact le_trans (min_le_left _ _) hx0
    have h3 := hx'_dem.2.2 (fun _ ↦ 1 / 3) (fun _ ↦ by norm_num)
      (by simp [p', dotProduct, Fin.sum_univ_two]; norm_num)
    simp only [leontiefUtility2_apply, min_self] at h3
    rw [leontiefUtility2_apply] at hx'u
    linarith
  have hnot_gale : ¬ IsGaleSubstitutes leontiefUtility2 := by
    intro hgs
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let q' : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hq_dom : q ∈ galePriceDomain leontiefUtility2 := by
      refine mem_galePriceDomain_iff.mpr ⟨fun _ ↦ zero_le_one, 1, zero_lt_one, 0, ?_⟩
      rintro _ ⟨z, ⟨hz, huz⟩, rfl⟩
      rw [galeObj_def, one_mul]
      have hlog := Real.log_le_sub_one_of_pos huz
      have hdot : q ⬝ᵥ z = z 0 + z 1 := by simp [q, dotProduct, Fin.sum_univ_two]
      rw [hdot]
      rw [leontiefUtility2_apply] at hlog ⊢
      linarith [min_le_left (z 0) (z 1), hz 1]
    have hq'_dom : q' ∈ galePriceDomain leontiefUtility2 := by
      refine mem_galePriceDomain_iff.mpr ⟨fun j ↦ by dsimp only [q']; split_ifs <;> norm_num,
        1, zero_lt_one, -1, ?_⟩
      rintro _ ⟨z, ⟨hz, huz⟩, rfl⟩
      rw [galeObj_def, one_mul]
      have hmin_le : leontiefUtility2 z ≤ z 1 := min_le_right _ _
      have hz1_pos : 0 < z 1 := lt_of_lt_of_le huz hmin_le
      have hlog := Real.log_le_log huz hmin_le
      have hlog2 := Real.log_le_sub_one_of_pos hz1_pos
      have hdot : q' ⬝ᵥ z = z 1 := by simp [q', dotProduct, Fin.sum_univ_two]
      linarith
    have hx_dem : x ∈ galeDemandSet leontiefUtility2 q 1 := by
      refine ⟨fun _ ↦ by norm_num, by simp [leontiefUtility2_apply, x],
        fun z hz huz ↦ ?_⟩
      have hmin_pos : 0 < min (z 0) (z 1) := huz
      have hlog := Real.log_le_sub_one_of_pos (div_pos hmin_pos (by norm_num : (0 : ℝ) < 1 / 2))
      rw [Real.log_div hmin_pos.ne' (by norm_num)] at hlog
      have hdot : q ⬝ᵥ z = z 0 + z 1 := by simp [q, dotProduct, Fin.sum_univ_two]
      have hdotx : q ⬝ᵥ x = 1 := by simp [q, x, dotProduct]
      simp only [galeObj_def, one_mul, hdot, hdotx, leontiefUtility2_apply, x, min_self]
      linarith [min_le_left (z 0) (z 1), min_le_right (z 0) (z 1)]
    obtain ⟨y', hy'_dem, hy'_le⟩ := hgs.1 1 zero_lt_one q hq_dom q' hq'_dom
      (fun j ↦ by dsimp only [q, q']; split_ifs <;> norm_num) x hx_dem
    have hy'_obj := hy'_dem.2.2 (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (by simp [leontiefUtility2_apply])
    have hy'1_le : y' 1 ≤ 1 / 2 := hy'_le 1 rfl
    have hy'1_pos : 0 < y' 1 := lt_of_lt_of_le hy'_dem.2.1 (min_le_right _ _)
    have hlog1 := Real.log_le_log hy'_dem.2.1 (min_le_right (y' 0) (y' 1))
    have hlog2 := Real.log_lt_sub_one_of_pos hy'1_pos (by linarith : y' 1 ≠ 1)
    have hdot' : q' ⬝ᵥ y' = y' 1 := by simp [q', dotProduct, Fin.sum_univ_two]
    have hdot1 : q' ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
      simp [q', dotProduct, Fin.sum_univ_two]
    simp only [galeObj_def, one_mul, hdot', hdot1, leontiefUtility2_apply, min_self,
      Real.log_one] at hy'_obj
    rw [leontiefUtility2_apply] at hlog1
    linarith
  exact ⟨isUtilityFun_leontiefUtility2, isPositivelyHomogeneous_leontiefUtility2,
    hnot_wgs, hnot_gale⟩

/-- Capped 2-good Leontief utility `x ↦ min (min (x 0) (x 1)) 1`. -/
def cappedLeontiefUtility2 (x : Fin 2 → ℝ) : ℝ := min (min (x 0) (x 1)) 1

theorem cappedLeontiefUtility2_def (x : Fin 2 → ℝ) :
    cappedLeontiefUtility2 x = min (min (x 0) (x 1)) 1 := rfl

@[simp, grind =]
theorem cappedLeontiefUtility2_apply (x : Fin 2 → ℝ) :
    cappedLeontiefUtility2 x = min (min (x 0) (x 1)) 1 := rfl

/-- `cappedLeontiefUtility2` satisfies `IsUtilityFun` while lying outside Gale-substitutes,
weak gross substitutes, and positively homogeneous utilities (`fig:containment`). -/
theorem cappedLeontiefUtility2_concave_not_gale_not_wgs_not_homogeneous :
    IsUtilityFun cappedLeontiefUtility2 ∧ ¬ IsGaleSubstitutes cappedLeontiefUtility2 ∧
      ¬ IsWeakGrossSubstitutes cappedLeontiefUtility2 ∧
      ¬ IsPositivelyHomogeneous cappedLeontiefUtility2 := by
  have hu_util : IsUtilityFun cappedLeontiefUtility2 :=
    { map_zero := by simp [cappedLeontiefUtility2]
      concaveOn := ⟨convex_nonnegOrthant (Fin 2), fun x _ y _ a c ha hc hab ↦ by
        simp only [cappedLeontiefUtility2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine le_min (le_min
          (by nlinarith [min_le_left (x 0) (x 1), min_le_left (y 0) (y 1),
            min_le_left (min (x 0) (x 1)) 1, min_le_left (min (y 0) (y 1)) 1])
          (by nlinarith [min_le_right (x 0) (x 1), min_le_right (y 0) (y 1),
            min_le_left (min (x 0) (x 1)) 1, min_le_left (min (y 0) (y 1)) 1])) ?_
        have hx1 := min_le_right (min (x 0) (x 1)) 1
        have hy1 := min_le_right (min (y 0) (y 1)) 1
        nlinarith⟩
      continuousOn := (((continuous_apply 0).min (continuous_apply 1)).min
        continuous_const).continuousOn
      monotoneOn := fun _ _ _ _ hxy ↦
        min_le_min_right 1 (min_le_min (hxy 0) (hxy 1))
      exists_pos := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [cappedLeontiefUtility2]⟩ }
  have hnot_hom : ¬ IsPositivelyHomogeneous cappedLeontiefUtility2 := by
    intro hhom
    have h := hhom (fun _ ↦ 1) (fun _ ↦ zero_le_one) 2 zero_lt_two
    simp only [cappedLeontiefUtility2_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h
    norm_num at h
  have hnot_wgs : ¬ IsWeakGrossSubstitutes cappedLeontiefUtility2 := by
    intro hwgs
    let p : Fin 2 → ℝ := fun _ ↦ 1
    let p' : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 1
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hx_dem : x ∈ demandSet cappedLeontiefUtility2 p 1 := by
      refine ⟨fun _ ↦ by norm_num, by simp [p, x, dotProduct], fun y _ hyb ↦ ?_⟩
      simp only [p, dotProduct, Fin.sum_univ_two, one_mul] at hyb
      simp only [cappedLeontiefUtility2_apply, x]
      have hmin : min (y 0) (y 1) ≤ 1 / 2 := by
        linarith [min_le_left (y 0) (y 1), min_le_right (y 0) (y 1)]
      have hmin2 : min (min (y 0) (y 1)) 1 ≤ 1 / 2 := le_trans (min_le_left _ _) hmin
      have hval : min (min (1 / 2 : ℝ) (1 / 2)) 1 = 1 / 2 := by norm_num
      exact hmin2.trans_eq hval.symm
    obtain ⟨x', hx'_dem, hx'_ge⟩ := hwgs 1 zero_lt_one p (fun _ ↦ zero_le_one)
      (fun _ ↦ zero_lt_one) p' (fun j ↦ by dsimp only [p']; split_ifs <;> norm_num)
      (fun j ↦ by dsimp only [p, p']; split_ifs <;> norm_num) x hx_dem
    have h1 := hx'_ge 1 rfl
    have hx'b := hx'_dem.2.1
    simp only [p', dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      one_mul] at hx'b
    have hx'u : cappedLeontiefUtility2 x' ≤ 1 / 4 := by
      simp only [cappedLeontiefUtility2_apply]
      have hx0 : x' 0 ≤ 1 / 4 := by
        simp only [x] at h1
        linarith
      exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hx0)
    have h3 := hx'_dem.2.2 (fun _ ↦ 1 / 3) (fun _ ↦ by norm_num)
      (by simp [p', dotProduct, Fin.sum_univ_two]; norm_num)
    simp only [cappedLeontiefUtility2_apply] at h3
    norm_num at h3
    rw [cappedLeontiefUtility2_apply] at hx'u
    have hmin : 1 / 3 ≤ min (min (x' 0) (x' 1)) 1 :=
      le_min (le_min h3.1 h3.2) (by norm_num)
    linarith
  have hnot_gale : ¬ IsGaleSubstitutes cappedLeontiefUtility2 := by
    intro hgs
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let q' : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
    let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hq_dom : q ∈ galePriceDomain cappedLeontiefUtility2 := by
      refine mem_galePriceDomain_iff.mpr ⟨fun _ ↦ zero_le_one, 1, zero_lt_one, 0, ?_⟩
      rintro _ ⟨z, ⟨hz, huz⟩, rfl⟩
      rw [galeObj_def, one_mul]
      have hlog := Real.log_le_sub_one_of_pos huz
      have hdot : q ⬝ᵥ z = z 0 + z 1 := by simp [q, dotProduct, Fin.sum_univ_two]
      have hle : cappedLeontiefUtility2 z ≤ z 0 + z 1 :=
        le_trans (min_le_left _ _) (by linarith [min_le_left (z 0) (z 1), hz 1])
      linarith
    have hq'_dom : q' ∈ galePriceDomain cappedLeontiefUtility2 := by
      refine mem_galePriceDomain_iff.mpr ⟨fun j ↦ by dsimp only [q']; split_ifs <;> norm_num,
        1, zero_lt_one, 0, ?_⟩
      rintro _ ⟨z, ⟨hz, huz⟩, rfl⟩
      rw [galeObj_def, one_mul]
      have hle1 : cappedLeontiefUtility2 z ≤ 1 := min_le_right _ _
      have hlog := Real.log_le_log huz hle1
      have hdot : 0 ≤ q' ⬝ᵥ z := by simp [q', dotProduct, Fin.sum_univ_two, hz 1]
      rw [Real.log_one] at hlog
      linarith
    have hx_dem : x ∈ galeDemandSet cappedLeontiefUtility2 q 1 := by
      refine ⟨fun _ ↦ by norm_num, by simp [cappedLeontiefUtility2_apply, x],
        fun z hz huz ↦ ?_⟩
      have hlog := Real.log_le_sub_one_of_pos (div_pos huz (by norm_num : (0 : ℝ) < 1 / 2))
      rw [Real.log_div huz.ne' (by norm_num)] at hlog
      have hdot : q ⬝ᵥ z = z 0 + z 1 := by simp [q, dotProduct, Fin.sum_univ_two]
      have hdotx : q ⬝ᵥ x = 1 := by simp [q, x, dotProduct]
      have hle2 : 2 * min (min (z 0) (z 1)) 1 ≤ z 0 + z 1 := by
        have h1 := min_le_left (min (z 0) (z 1)) 1
        linarith [min_le_left (z 0) (z 1), min_le_right (z 0) (z 1)]
      have hdiv : min (min (z 0) (z 1)) 1 / (1 / 2 : ℝ) = 2 * min (min (z 0) (z 1)) 1 := by
        ring
      simp only [galeObj_def, one_mul, hdot, hdotx, cappedLeontiefUtility2_apply, x]
      rw [cappedLeontiefUtility2_apply] at hlog
      rw [hdiv] at hlog
      have hval : min (min (1 / 2 : ℝ) (1 / 2)) 1 = 1 / 2 := by norm_num
      rw [hval]
      linarith
    obtain ⟨y', hy'_dem, hy'_le⟩ := hgs.1 1 zero_lt_one q hq_dom q' hq'_dom
      (fun j ↦ by dsimp only [q, q']; split_ifs <;> norm_num) x hx_dem
    have hy'_obj := hy'_dem.2.2 (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (by simp [cappedLeontiefUtility2_apply])
    have hy'1_le : y' 1 ≤ 1 / 2 := hy'_le 1 rfl
    have hy'_le_y1 : cappedLeontiefUtility2 y' ≤ y' 1 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hy'1_pos : 0 < y' 1 := lt_of_lt_of_le hy'_dem.2.1 hy'_le_y1
    have hlog1 := Real.log_le_log hy'_dem.2.1 hy'_le_y1
    have hlog2 := Real.log_lt_sub_one_of_pos hy'1_pos (by linarith : y' 1 ≠ 1)
    have hdot' : q' ⬝ᵥ y' = y' 1 := by simp [q', dotProduct, Fin.sum_univ_two]
    have hdot1 : q' ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by
      simp [q', dotProduct, Fin.sum_univ_two]
    simp only [galeObj_def, one_mul, hdot', hdot1, cappedLeontiefUtility2_apply, min_self,
      Real.log_one] at hy'_obj
    rw [cappedLeontiefUtility2_apply] at hlog1
    linarith
  exact ⟨hu_util, hnot_gale, hnot_wgs, hnot_hom⟩

end FigContainment

end Papers.arxiv_2402_09994
