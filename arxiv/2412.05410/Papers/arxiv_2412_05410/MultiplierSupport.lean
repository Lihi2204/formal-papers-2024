/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam H. Fuller, Pradyut Karmakar, "Fourier
   coefficients and rapid decay in reduced groupoid C*-algebras", arXiv:2412.05410,
   https://arxiv.org/abs/2412.05410, DOI: https://doi.org/10.1090/proc/17429. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.HaagerupProperty
public import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.PositiveDefiniteMultiplier
public import Papers.arxiv_2412_05410.SchwartzSupport

/-!
# Positive-Definite Multipliers, CND Length Functions, and Product Permanence

Formalization of Section 3.3 of Fuller--Karmakar (`arXiv:2412.05410v1`),
*"Fourier coefficients and rapid decay in reduced groupoid C*-algebras"*, under standard Lean
axioms:

1. **Positive-definite functions and Schur multipliers (`IsGroupoidPositiveDefinite`,
   `schurMultiplierCP`, `schurMultiplier_norm_eq_iSup_unit`, `schurMultiplier_norm_eq_iSup`)**:
   Bounded continuous positive-definite functions $k \colon G \to \mathbb{C}$ induce completely
   positive Schur multipliers $M_k$ on $C_r^*(\Sigma; G)$ satisfying
   $\|M_k\| = \sup_{x \in G^{(0)}} |k(x)| = \sup_{\gamma \in G} |k(\gamma)|$.
2. **Strong approximation by Schur multipliers (`schurMultiplier_net_tendsto`)**:
   Uniformly bounded directed nets $(k_i)_{i \in I}$ of continuous positive-definite functions
   converging uniformly to $1$ on compact subsets satisfy $\|M_{k_i}(a) - a\|_r \to 0$ for every
   $a \in C_r^*(\Sigma; G)$.
3. **Conditionally negative definite length support recovery
   (`cnd_length_rapidDecay_openSupport_approx`)**:
   Using exponential multipliers $k_n(\gamma) = \exp(-L(\gamma)/(n+1))$ and Theorem 3.9, if
   $\Sigma \to G$ has the rapid decay property with respect to a continuous conditionally negative
   definite length function $L$, then every $a \in C_r^*(\Sigma; G)$ belongs to
   $\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where $U = \mathrm{supp}(a)$.
4. **Product permanence and twist invariance (`isLengthFunction_fst`,
   `isGroupoidConditionallyNegDef_fst`, `isLocallyProperNegativeType_fst`,
   `hasRapidDecay_of_trivialTwist`, `hasRapidDecay_prod_of_compactSpace`)**:
   Rapid decay with respect to $L$ implies rapid decay for arbitrary twists $E$, and pulling back
   $L$ or $\psi$ to $G \times H$ for a compact étale groupoid $H$ preserves length functions,
   conditional negative definiteness, local properness, and the rapid decay property
   (Weygandt, Proposition 4.2).
-/

public section

open scoped Topology InnerProductSpace ComplexOrder CStarAlgebra
open Filter CategoryTheory Topology

namespace Papers.arxiv_2412_05410

open CStarAlgebra.EtaleGroupoid

/-! ### Positive-Definite Functions and Schur Multipliers (Definition 3.10 & Prop. 3.11) -/

section PositiveDefiniteAndSchur

variable {G : Type*} [Category G] [IsGroupoid G]

/-- A function $k \colon G \to \mathbb{C}$ is *positive-definite* on $G$ if for every
$x \in G^{(0)}$ and finite tuple $\gamma_1, \dots, \gamma_n \in G_x$, the matrix
$[k(\gamma_i \gamma_j^{-1})]_{1 \le i,j \le n}$ is positive semidefinite
(Definition 3.10 of Fuller--Karmakar). -/
abbrev IsGroupoidPositiveDefinite (k : Quiver.Total G → ℂ) : Prop :=
  CStarAlgebra.EtaleGroupoid.IsGroupoidPositiveDefinite k

variable [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

/-- Completely positive Schur multiplier $M_k \colon C_r^*(\Sigma; G) \to C_r^*(\Sigma; G)$
associated with a bounded continuous positive-definite function $k \colon G \to \mathbb{C}$
(Proposition 3.11 of Fuller--Karmakar). -/
@[expose] noncomputable def schurMultiplierCP (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ReducedGroupoidCStar E →CP ReducedGroupoidCStar E :=
  CStarAlgebra.EtaleGroupoid.schurMultiplierCP E k hkpd hk hkbdd

/-- Definitional formula for `schurMultiplierCP`. -/
theorem schurMultiplierCP_def (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    schurMultiplierCP E k hkpd hk hkbdd =
      CStarAlgebra.EtaleGroupoid.schurMultiplierCP E k hkpd hk hkbdd := rfl

/-- Evaluation formula for `schurMultiplierCP`. -/
@[simp] theorem schurMultiplierCP_apply (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (a : ReducedGroupoidCStar E) :
    schurMultiplierCP E k hkpd hk hkbdd a = schurMultiplier E k hkpd hk hkbdd a :=
  CStarAlgebra.EtaleGroupoid.schurMultiplierCP_apply E k hkpd hk hkbdd a

/-- Action of `schurMultiplierCP` on compactly supported sections $f \in C_c(\Sigma; G)$. -/
theorem schurMultiplierCP_toReducedGroupoidCStar (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) (f : CompactlySupportedSection E) :
    schurMultiplierCP E k hkpd hk hkbdd (toReducedGroupoidCStar E f) =
      toReducedGroupoidCStar E (f.smulFun k hk) := by
  rw [schurMultiplierCP_apply, schurMultiplier_toReducedGroupoidCStar]

/-- Operator norm identity $\|M_k\| = \sup_{x \in G^{(0)}} |k(x)|$ (Proposition 3.11). -/
theorem schurMultiplier_norm_eq_iSup_unit (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ‖schurMultiplier E k hkpd hk hkbdd‖ = ⨆ x : G, ‖k (gunit x)‖ := by
  by_cases hG : Nonempty G
  · exact norm_schurMultiplier_eq_iSup_unit E k hkpd hk hkbdd
  · have : IsEmpty G := not_nonempty_iff.mp hG
    rw [Real.iSup_of_isEmpty]
    exact le_antisymm (norm_schurMultiplier_le E k hkpd hk hkbdd le_rfl isEmptyElim)
      (norm_nonneg _)

/-- Operator norm identity $\|M_k\| = \sup_{\gamma \in G} |k(\gamma)|$ (Proposition 3.11). -/
theorem schurMultiplier_norm_eq_iSup (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ‖schurMultiplier E k hkpd hk hkbdd‖ = ⨆ γ : Quiver.Total G, ‖k γ‖ := by
  by_cases hG : Nonempty G
  · exact norm_schurMultiplier_eq_iSup E k hkpd hk hkbdd
  · have : IsEmpty G := not_nonempty_iff.mp hG
    have : IsEmpty (Quiver.Total G) := ⟨fun γ ↦ IsEmpty.false γ.left⟩
    rw [Real.iSup_of_isEmpty]
    exact le_antisymm (norm_schurMultiplier_le E k hkpd hk hkbdd le_rfl isEmptyElim)
      (norm_nonneg _)

/-- Combined statement of Proposition 3.11 of Fuller--Karmakar (`cpm`): existence of the
completely positive bounded Schur multiplier extending $f \mapsto kf$ with exact operator norm
identities. -/
theorem schurMultiplier_exists_and_norm (E : Twist G) (k : Quiver.Total G → ℂ)
    (hkpd : IsGroupoidPositiveDefinite k) (hk : Continuous k)
    (hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C) :
    ∃ (M_k : ReducedGroupoidCStar E →CP ReducedGroupoidCStar E)
      (M_op : ReducedGroupoidCStar E →L[ℂ] ReducedGroupoidCStar E),
      (∀ a : ReducedGroupoidCStar E, M_k a = M_op a) ∧
      (∀ f : CompactlySupportedSection E,
        M_k (toReducedGroupoidCStar E f) = toReducedGroupoidCStar E (f.smulFun k hk)) ∧
      ‖M_op‖ = ⨆ x : G, ‖k (gunit x)‖ ∧
      ‖M_op‖ = ⨆ γ : Quiver.Total G, ‖k γ‖ :=
  ⟨schurMultiplierCP E k hkpd hk hkbdd, schurMultiplier E k hkpd hk hkbdd,
    schurMultiplierCP_apply E k hkpd hk hkbdd,
    schurMultiplierCP_toReducedGroupoidCStar E k hkpd hk hkbdd,
    schurMultiplier_norm_eq_iSup_unit E k hkpd hk hkbdd,
    schurMultiplier_norm_eq_iSup E k hkpd hk hkbdd⟩

/-! ### Strong Convergence of Schur Multipliers (Theorem 3.12) -/

/-- **Theorem 3.12 of Fuller--Karmakar (`thm: mult approx`)**: if $(k_i)_{i \in I}$ is a
uniformly bounded directed net of continuous positive-definite functions on $G$ converging
uniformly to $1$ on compact subsets of $G$, then $\|M_{k_i}(a) - a\|_r \to 0$ for every
$a \in C_r^*(\Sigma; G)$. -/
theorem schurMultiplier_net_tendsto {I : Type*} [Preorder I]
    (E : Twist G) (k : I → Quiver.Total G → ℂ)
    (hkpd : ∀ i : I, IsGroupoidPositiveDefinite (k i))
    (hk : ∀ i : I, Continuous (k i))
    {M : ℝ} (hMbdd : ∀ (i : I) (γ : Quiver.Total G), ‖k i γ‖ ≤ M)
    (hunif : ∀ K : Set (Quiver.Total G), IsCompact K →
      TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K)
    (a : ReducedGroupoidCStar E) :
    Tendsto (fun i : I ↦ schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ a)
      atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M' : ℝ := max M 0
  have hM0 : 0 ≤ M' := le_max_right M 0
  have hM'_pos : 0 < M' + 1 := add_pos_of_nonneg_of_pos hM0 zero_lt_one
  obtain ⟨y, ⟨f_N, rfl⟩, hf_dist⟩ := Metric.mem_closure_iff.mp
    (denseRange_toReducedGroupoidCStar E a) (ε / (3 * (M' + 1))) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_schurMultiplier_toReducedGroupoidCStar E k
    hkpd hk (fun i ↦ ⟨M, hMbdd i⟩) hunif f_N) (ε / 3) (by positivity)] with i hi
  have hop_norm : ‖schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩‖ ≤ M' + 1 :=
    norm_schurMultiplier_le E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ hM'_pos.le
      fun x ↦ (hMbdd i (gunit x)).trans
        ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
  have h1 : dist (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ a)
      (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ (toReducedGroupoidCStar E f_N)) <
      ε / 3 := by
    calc dist (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ a)
          (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ (toReducedGroupoidCStar E f_N))
        ≤ ‖schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩‖ *
            dist a (toReducedGroupoidCStar E f_N) := by
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          exact (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩).le_opNorm _
      _ ≤ (M' + 1) * dist a (toReducedGroupoidCStar E f_N) :=
          mul_le_mul_of_nonneg_right hop_norm dist_nonneg
      _ < (M' + 1) * (ε / (3 * (M' + 1))) := mul_lt_mul_of_pos_left hf_dist hM'_pos
      _ = ε / 3 := by field_simp [hM'_pos.ne']
  have h3 : dist (toReducedGroupoidCStar E f_N) a < ε / 3 := by
    rw [dist_comm]
    exact hf_dist.trans_le (div_le_div_of_nonneg_left hε.le (by positivity)
      (by linarith : 3 ≤ 3 * (M' + 1)))
  calc dist (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ a) a
      ≤ dist (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩ a)
            (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩
              (toReducedGroupoidCStar E f_N)) +
          dist (schurMultiplier E (k i) (hkpd i) (hk i) ⟨M, hMbdd i⟩
            (toReducedGroupoidCStar E f_N)) (toReducedGroupoidCStar E f_N) +
          dist (toReducedGroupoidCStar E f_N) a :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hi) h3
    _ = ε := by ring

end PositiveDefiniteAndSchur

/-! ### Fourier Coefficients in $\ell^2$ and Exponential Multipliers into Schwartz Spaces -/

section CNDLengthSupport

variable {G : Type*} [Category G] [IsGroupoid G] [TopologicalSpace G]
  [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]

private lemma exists_exp_poly_bound (p : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 0 ≤ x → Real.exp (-t * x) * (1 + x) ^ p ≤ B := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-t * x) * (1 + x) ^ p) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ Real.exp (-t * x) * (1 + x) ^ p) =
        fun x ↦ (Real.exp (t * x))⁻¹ * (1 + x) ^ p := by
      ext x; rw [neg_mul, Real.exp_neg]
    rw [heq]
    have h1 : Tendsto (fun y : ℝ ↦ (1 + y / t) ^ p * (Real.exp y)⁻¹) atTop (𝓝 0) := by
      have hpow : ∀ y : ℝ, (1 + y / t) ^ p =
          ∑ k ∈ Finset.range (p + 1), ((p.choose k : ℝ) / t ^ k) * y ^ k := fun y ↦ by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_pow, one_pow, mul_one]
        ring
      simp_rw [hpow, Finset.sum_mul]
      rw [← Finset.sum_const_zero (s := Finset.range (p + 1))]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have hk := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul
        ((p.choose k : ℝ) / t ^ k)
      rw [mul_zero] at hk
      exact hk.congr fun y ↦ by rw [Real.exp_neg]; ring
    have hcomp := h1.comp (tendsto_id.const_mul_atTop ht)
    refine hcomp.congr fun x ↦ ?_
    simp only [Function.comp_apply, id_eq]
    rw [mul_div_cancel_left₀ x ht.ne', mul_comm]
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let R₀ := max R 0
  have hcont : Continuous fun x : ℝ ↦ Real.exp (-t * x) * (1 + x) ^ p :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((continuous_const.add continuous_id).pow p)
  obtain ⟨x₀, _, hmax⟩ := (isCompact_Icc (a := 0) (b := R₀)).exists_isMaxOn
    ⟨0, Set.left_mem_Icc.mpr (le_max_right R 0)⟩ hcont.continuousOn
  let B := max (Real.exp (-t * x₀) * (1 + x₀) ^ p) 2
  refine ⟨B, by positivity, fun x hx0 ↦ ?_⟩
  by_cases hxR : x ≤ R₀
  · exact (hmax ⟨hx0, hxR⟩).trans (le_max_left _ 2)
  · have hxR' : R₀ < x := lt_of_not_ge hxR
    have hR_le : R ≤ x := (le_max_left R 0).trans hxR'.le
    have hdist := hR x hR_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) p))] at hdist
    exact hdist.le.trans ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ 2))

private lemma fourierCoeff_hasFiniteTwoNorm_and_le {E : Twist G} (a : ReducedGroupoidCStar E) :
    HasFiniteTwoNorm E (fourierCoeff a) ∧ CStarAlgebra.EtaleGroupoid.twoNorm E (fourierCoeff a) ≤
      ‖a‖ := by
  have hex : ∀ n : ℕ, ∃ g : CompactlySupportedSection E,
      ‖a - toReducedGroupoidCStar E g‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨g, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
      (denseRange_toReducedGroupoidCStar E a) (1 / ((n : ℝ) + 1)) (by positivity)
    rw [dist_eq_norm] at hy
    exact ⟨g, hy⟩
  choose g hg using hex
  have hconv : ∀ γ : Quiver.Total G,
      Tendsto (fun n : ℕ ↦ (g n) γ) atTop (𝓝 (fourierCoeff a γ)) := fun γ ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdiff : (g n) γ - fourierCoeff a γ =
        fourierCoeff (toReducedGroupoidCStar E (g n) - a) γ := by
      rw [map_sub, fourierCoeff_toReducedGroupoidCStar]; rfl
    rw [hdiff]
    calc ‖fourierCoeff (toReducedGroupoidCStar E (g n) - a) γ‖
        ≤ ‖fourierCoeff (toReducedGroupoidCStar E (g n) - a)‖ :=
          VanishingAtInfinitySection.norm_apply_le _ _
      _ ≤ ‖toReducedGroupoidCStar E (g n) - a‖ := norm_fourierCoeff_le _
      _ = ‖a - toReducedGroupoidCStar E (g n)‖ := norm_sub_rev _ _
      _ < 1 / ((n : ℝ) + 1) := hg n
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hgn_le : ∀ n : ℕ, (g n).reducedNorm ≤ ‖a‖ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [CompactlySupportedSection.reducedNorm_def]
    calc ‖toReducedGroupoidCStar E (g n)‖
        = ‖a - (a - toReducedGroupoidCStar E (g n))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - toReducedGroupoidCStar E (g n)‖ := norm_sub_le _ _
      _ ≤ ‖a‖ + 1 / ((n : ℝ) + 1) := by linarith [hg n]
  have hsrc : ∀ x : G, Summable (fun η : SourceFiber G x ↦ ‖fourierCoeff a η.1‖ ^ 2) ∧
      sourceTwoSum E (fourierCoeff a) x ≤ ‖a‖ ^ 2 := fun x ↦ by
    have hfin : ∀ s : Finset (SourceFiber G x),
        ∑ η ∈ s, ‖fourierCoeff a η.1‖ ^ 2 ≤ ‖a‖ ^ 2 := fun s ↦ by
      refine le_of_tendsto_of_tendsto'
        (tendsto_finsetSum s fun η _ ↦
          (continuous_norm.pow 2).continuousAt.tendsto.comp (hconv η.1))
        (by
          have hlim : Tendsto (fun n : ℕ ↦ (‖a‖ + 1 / ((n : ℝ) + 1)) ^ 2) atTop
              (𝓝 ((‖a‖ + 0) ^ 2)) :=
            (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2
          simpa only [add_zero] using hlim)
        fun n ↦ ?_
      have hle_sum : ∑ η ∈ s, ‖(g n) η.1‖ ^ 2 ≤
          sourceTwoSum E (g n).toVanishingAtInfinitySection x := by
        rw [sourceTwoSum_def]
        exact ((g n).hasFiniteTwoNorm.1 x).sum_le_tsum s fun _ _ ↦ sq_nonneg _
      have htwo := fiberTwoNorm_le_twoNorm (g n).hasFiniteTwoNorm x
      rw [fiberTwoNorm_def, Real.sqrt_le_iff, ← CompactlySupportedSection.twoNorm_def] at htwo
      calc ∑ η ∈ s, ‖(g n) η.1‖ ^ 2
          ≤ sourceTwoSum E (g n).toVanishingAtInfinitySection x := hle_sum
        _ ≤ max (sourceTwoSum E (g n).toVanishingAtInfinitySection x)
              (rangeTwoSum E (g n).toVanishingAtInfinitySection x) := le_max_left _ _
        _ ≤ (g n).twoNorm ^ 2 := htwo.2
        _ ≤ (g n).reducedNorm ^ 2 :=
            (sq_le_sq₀ (g n).twoNorm_nonneg (g n).reducedNorm_nonneg).mpr
              (g n).twoNorm_le_reducedNorm
        _ ≤ (‖a‖ + 1 / ((n : ℝ) + 1)) ^ 2 :=
            (sq_le_sq₀ (g n).reducedNorm_nonneg (by positivity)).mpr (hgn_le n)
    have hsumm : Summable fun η : SourceFiber G x ↦ ‖fourierCoeff a η.1‖ ^ 2 :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsumm, by rw [sourceTwoSum_def]; exact hsumm.tsum_le_of_sum_le hfin⟩
  have hrng : ∀ x : G, Summable (fun α : RangeFiber G x ↦ ‖fourierCoeff a α.1‖ ^ 2) ∧
      rangeTwoSum E (fourierCoeff a) x ≤ ‖a‖ ^ 2 := fun x ↦ by
    have hfin : ∀ s : Finset (RangeFiber G x),
        ∑ α ∈ s, ‖fourierCoeff a α.1‖ ^ 2 ≤ ‖a‖ ^ 2 := fun s ↦ by
      refine le_of_tendsto_of_tendsto'
        (tendsto_finsetSum s fun α _ ↦
          (continuous_norm.pow 2).continuousAt.tendsto.comp (hconv α.1))
        (by
          have hlim : Tendsto (fun n : ℕ ↦ (‖a‖ + 1 / ((n : ℝ) + 1)) ^ 2) atTop
              (𝓝 ((‖a‖ + 0) ^ 2)) :=
            (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).pow 2
          simpa only [add_zero] using hlim)
        fun n ↦ ?_
      have hle_sum : ∑ α ∈ s, ‖(g n) α.1‖ ^ 2 ≤
          rangeTwoSum E (g n).toVanishingAtInfinitySection x := by
        rw [rangeTwoSum_def]
        exact ((g n).hasFiniteTwoNorm.2.1 x).sum_le_tsum s fun _ _ ↦ sq_nonneg _
      have htwo := fiberTwoNorm_le_twoNorm (g n).hasFiniteTwoNorm x
      rw [fiberTwoNorm_def, Real.sqrt_le_iff, ← CompactlySupportedSection.twoNorm_def] at htwo
      calc ∑ α ∈ s, ‖(g n) α.1‖ ^ 2
          ≤ rangeTwoSum E (g n).toVanishingAtInfinitySection x := hle_sum
        _ ≤ max (sourceTwoSum E (g n).toVanishingAtInfinitySection x)
              (rangeTwoSum E (g n).toVanishingAtInfinitySection x) := le_max_right _ _
        _ ≤ (g n).twoNorm ^ 2 := htwo.2
        _ ≤ (g n).reducedNorm ^ 2 :=
            (sq_le_sq₀ (g n).twoNorm_nonneg (g n).reducedNorm_nonneg).mpr
              (g n).twoNorm_le_reducedNorm
        _ ≤ (‖a‖ + 1 / ((n : ℝ) + 1)) ^ 2 :=
            (sq_le_sq₀ (g n).reducedNorm_nonneg (by positivity)).mpr (hgn_le n)
    have hsumm : Summable fun α : RangeFiber G x ↦ ‖fourierCoeff a α.1‖ ^ 2 :=
      summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsumm, by rw [rangeTwoSum_def]; exact hsumm.tsum_le_of_sum_le hfin⟩
  have hfin2 : HasFiniteTwoNorm E (fourierCoeff a) :=
    ⟨fun x ↦ (hsrc x).1, fun x ↦ (hrng x).1,
      ⟨‖a‖ ^ 2, by rintro _ ⟨x, rfl⟩; exact max_le (hsrc x).2 (hrng x).2⟩⟩
  refine ⟨hfin2, twoNorm_le_of_forall_fiberTwoNorm_le (norm_nonneg a) fun x ↦ ?_⟩
  rw [fiberTwoNorm_def, Real.sqrt_le_iff]
  exact ⟨norm_nonneg a, max_le (hsrc x).2 (hrng x).2⟩

/-- Every element $a \in C_r^*(\Sigma; G)$ has Fourier coefficient section of finite $2$-norm. -/
theorem hasFiniteTwoNorm_fourierCoeff {E : Twist G} (a : ReducedGroupoidCStar E) :
    HasFiniteTwoNorm E (fourierCoeff a) :=
  (fourierCoeff_hasFiniteTwoNorm_and_le a).1

/-- Groupoid $2$-norm bound $\|j(a)\|_2 \le \|a\|_r$ for all $a \in C_r^*(\Sigma; G)$. -/
theorem twoNorm_fourierCoeff_le_norm {E : Twist G} (a : ReducedGroupoidCStar E) :
    twoNorm E (fourierCoeff a) ≤ ‖a‖ :=
  (fourierCoeff_hasFiniteTwoNorm_and_le a).2

/-- Exponential Schur multipliers $\gamma \mapsto \mathrm{e}^{-t\psi(\gamma)}$ map
$C_r^*(\Sigma; G)$ into the Sobolev–Schwartz space $H^{2,\psi,p}(\Sigma; G)$ for every $t > 0$
and $p \in \mathbb{N}$. -/
theorem exp_schurMultiplier_mem_schwartzSobolev {E : Twist G}
    {ψ : Quiver.Total G → ℝ} (hψ : IsGroupoidConditionallyNegDef ψ) (hψcont : Continuous ψ)
    (hψunit : ∀ x : G, ψ (gunit x) = 0) {t : ℝ} (ht : 0 < t)
    (p : ℕ) (a : ReducedGroupoidCStar E) :
    let k : Quiver.Total G → ℂ := fun γ ↦ (Real.exp (-t * ψ γ) : ℂ)
    have hkpd : IsGroupoidPositiveDefinite k := isGroupoidPositiveDefinite_exp_neg hψ ht.le
    have hkcont : Continuous k :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hψcont))
    have hkbdd : ∃ C : ℝ, ∀ γ : Quiver.Total G, ‖k γ‖ ≤ C :=
      ⟨1, fun γ ↦ by
        simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        nlinarith [hψ.nonneg hψunit γ]⟩
    fourierCoeff (schurMultiplier E k hkpd hkcont hkbdd a) ∈ SchwartzSobolevSpace E ψ p := by
  intro k hkpd hkcont hkbdd
  obtain ⟨B, hB0, hB⟩ := exists_exp_poly_bound p ht
  have hschwartz_le_two : ∀ u : VanishingAtInfinitySection E,
      HasFiniteTwoNorm E u →
      HasFiniteSchwartzNorm E ψ p (u.smulFun k hkcont hkbdd) ∧
        CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p (u.smulFun k hkcont hkbdd) ≤
          B * CStarAlgebra.EtaleGroupoid.twoNorm E u := by
    intro u hu
    have hpt : ∀ γ : Quiver.Total G,
        ‖(u.smulFun k hkcont hkbdd) γ‖ ^ 2 * (1 + ψ γ) ^ (2 * p) ≤ B ^ 2 * ‖u γ‖ ^ 2 := by
      intro γ
      have hψ0 : 0 ≤ ψ γ := hψ.nonneg hψunit γ
      calc ‖(u.smulFun k hkcont hkbdd) γ‖ ^ 2 * (1 + ψ γ) ^ (2 * p)
          = ‖u γ‖ ^ 2 * (Real.exp (-t * ψ γ) * (1 + ψ γ) ^ p) ^ 2 := by
            rw [VanishingAtInfinitySection.smulFun_apply, norm_smul, mul_pow]
            dsimp only [k]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
              mul_comm 2 p, pow_mul]
            ring
        _ ≤ ‖u γ‖ ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) p))
                hB0.le).mpr (hB (ψ γ) hψ0))
              (sq_nonneg _)
        _ = B ^ 2 * ‖u γ‖ ^ 2 := mul_comm _ _
    have hsumm_s : ∀ x : G,
        Summable fun η : SourceFiber G x ↦
          ‖(u.smulFun k hkcont hkbdd) η.1‖ ^ 2 * (1 + ψ η.1) ^ (2 * p) := fun x ↦
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
        (fun η ↦ hpt η.1) ((hu.1 x).const_smul (B ^ 2))
    have hsumm_r : ∀ x : G,
        Summable fun α : RangeFiber G x ↦
          ‖(u.smulFun k hkcont hkbdd) α.1‖ ^ 2 * (1 + ψ α.1) ^ (2 * p) := fun x ↦
      Summable.of_nonneg_of_le
        (fun _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
        (fun α ↦ hpt α.1) ((hu.2.1 x).const_smul (B ^ 2))
    have hfib_le : ∀ x : G,
        schwartzFiberNorm E ψ p (u.smulFun k hkcont hkbdd) x ≤
          B * CStarAlgebra.EtaleGroupoid.twoNorm E u := by
      intro x
      have hs : schwartzSourceSum E ψ p (u.smulFun k hkcont hkbdd) x ≤
          B ^ 2 * sourceTwoSum E u x := by
        rw [schwartzSourceSum_def, sourceTwoSum_def, ← tsum_mul_left]
        exact (hsumm_s x).tsum_le_tsum (fun η ↦ hpt η.1) ((hu.1 x).const_smul (B ^ 2))
      have hr : schwartzRangeSum E ψ p (u.smulFun k hkcont hkbdd) x ≤
          B ^ 2 * rangeTwoSum E u x := by
        rw [schwartzRangeSum_def, rangeTwoSum_def, ← tsum_mul_left]
        exact (hsumm_r x).tsum_le_tsum (fun α ↦ hpt α.1) ((hu.2.1 x).const_smul (B ^ 2))
      rw [schwartzFiberNorm_def, Real.sqrt_le_iff]
      refine ⟨mul_nonneg hB0.le (twoNorm_nonneg E u), max_le ?_ ?_⟩
      · have hx := fiberTwoNorm_le_twoNorm hu x
        rw [fiberTwoNorm_def, Real.sqrt_le_iff] at hx
        calc schwartzSourceSum E ψ p (u.smulFun k hkcont hkbdd) x
            ≤ B ^ 2 * sourceTwoSum E u x := hs
          _ ≤ B ^ 2 * max (sourceTwoSum E u x) (rangeTwoSum E u x) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg B)
          _ ≤ B ^ 2 * CStarAlgebra.EtaleGroupoid.twoNorm E u ^ 2 :=
              mul_le_mul_of_nonneg_left hx.2 (sq_nonneg B)
          _ = (B * CStarAlgebra.EtaleGroupoid.twoNorm E u) ^ 2 := by ring
      · have hx := fiberTwoNorm_le_twoNorm hu x
        rw [fiberTwoNorm_def, Real.sqrt_le_iff] at hx
        calc schwartzRangeSum E ψ p (u.smulFun k hkcont hkbdd) x
            ≤ B ^ 2 * rangeTwoSum E u x := hr
          _ ≤ B ^ 2 * max (sourceTwoSum E u x) (rangeTwoSum E u x) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg B)
          _ ≤ B ^ 2 * CStarAlgebra.EtaleGroupoid.twoNorm E u ^ 2 :=
              mul_le_mul_of_nonneg_left hx.2 (sq_nonneg B)
          _ = (B * CStarAlgebra.EtaleGroupoid.twoNorm E u) ^ 2 := by ring
    refine ⟨⟨hsumm_s, hsumm_r, ⟨(B * CStarAlgebra.EtaleGroupoid.twoNorm E u) ^ 2, ?_⟩⟩, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have hx := hfib_le x
      rw [schwartzFiberNorm_def, Real.sqrt_le_iff] at hx
      exact hx.2
    · exact schwartzNorm_le_of_forall_fiberNorm_le
        (mul_nonneg hB0.le (twoNorm_nonneg E u)) hfib_le
  rw [fourierCoeff_schurMultiplier, schwartzSobolevSpace_def, mem_schwartzSobolevSpace_iff]
  refine ⟨(hschwartz_le_two (fourierCoeff a) (hasFiniteTwoNorm_fourierCoeff a)).1, ?_⟩
  intro ε hε
  obtain ⟨_, ⟨g, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp
    (denseRange_toReducedGroupoidCStar E a) (ε / B) (div_pos hε hB0)
  rw [dist_eq_norm] at hy
  refine ⟨g.smulFun k hkcont, ?_⟩
  have hsub_eq : (fourierCoeff a).smulFun k hkcont hkbdd -
      (g.smulFun k hkcont).toVanishingAtInfinitySection =
      (fourierCoeff (a - toReducedGroupoidCStar E g)).smulFun k hkcont hkbdd := by
    ext γ
    rw [VanishingAtInfinitySection.sub_apply, VanishingAtInfinitySection.smulFun_apply,
      CompactlySupportedSection.toVanishingAtInfinitySection_apply,
      CompactlySupportedSection.smulFun_apply, VanishingAtInfinitySection.smulFun_apply,
      map_sub, fourierCoeff_toReducedGroupoidCStar, VanishingAtInfinitySection.sub_apply,
      CompactlySupportedSection.toVanishingAtInfinitySection_apply, smul_sub]
  rw [hsub_eq]
  have h2_fin := hasFiniteTwoNorm_fourierCoeff (a - toReducedGroupoidCStar E g)
  have h2_le := twoNorm_fourierCoeff_le_norm (a - toReducedGroupoidCStar E g)
  rw [twoNorm_def] at h2_le
  calc CStarAlgebra.EtaleGroupoid.schwartzNorm E ψ p
        ((fourierCoeff (a - toReducedGroupoidCStar E g)).smulFun k hkcont hkbdd)
      ≤ B * CStarAlgebra.EtaleGroupoid.twoNorm E
          (fourierCoeff (a - toReducedGroupoidCStar E g)) := (hschwartz_le_two _ h2_fin).2
    _ ≤ B * ‖a - toReducedGroupoidCStar E g‖ := mul_le_mul_of_nonneg_left h2_le hB0.le
    _ < B * (ε / B) := mul_lt_mul_of_pos_left hy hB0
    _ = ε := mul_div_cancel₀ ε hB0.ne'

omit [IsGroupoid G] [TopologicalSpace G] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)] in
/-- Uniform convergence of $\gamma \mapsto \exp(-\psi(\gamma)/(n+1))$ to $1$ on compact sets
for any continuous non-negative function $\psi \colon G \to \mathbb{R}$. -/
theorem exp_neg_tendstoUniformlyOn_one {ψ : Quiver.Total G → ℝ}
    (hψnonneg : ∀ γ : Quiver.Total G, 0 ≤ ψ γ) (hψcont : Continuous ψ)
    (K : Set (Quiver.Total G)) (hKc : IsCompact K) :
    TendstoUniformlyOn
      (fun (n : ℕ) (γ : Quiver.Total G) ↦ (Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) : ℂ))
      (fun _ ↦ (1 : ℂ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M, _, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ γ ∈ K, ψ γ ≤ M := by
    by_cases hKne : K.Nonempty
    · obtain ⟨γ₀, _, hmax⟩ := hKc.exists_isMaxOn hKne hψcont.continuousOn
      exact ⟨ψ γ₀, hψnonneg γ₀, fun γ hγK ↦ hmax hγK⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, le_rfl, fun γ hγK ↦ by simp [hKne] at hγK⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (show (0 : ℝ) < M + 1 by linarith))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn γ hγK ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hdiff : (Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) : ℂ) - 1 =
      ((Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) - 1 : ℝ) : ℂ) := by simp
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hle1 : Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hψnonneg γ, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hge := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)) * ψ γ)
  rw [abs_of_nonpos (by linarith), neg_sub]
  have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  calc 1 - Real.exp (-(1 / ((n : ℝ) + 1)) * ψ γ)
      ≤ (1 / ((n : ℝ) + 1)) * ψ γ := by linarith
    _ ≤ (1 / ((N : ℝ) + 1)) * (M + 1) :=
        mul_le_mul hn' (by linarith [hM γ hγK]) (hψnonneg γ) (by positivity)
    _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hN (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Theorem 3.13 of Fuller--Karmakar (`thm: negative RDP`)**: if $L$ is a continuous
conditionally negative definite length function on $G$ and $\Sigma \to G$ has the rapid decay
property with respect to $L$, then every $a \in C_r^*(\Sigma; G)$ lies in
$\overline{C_c(\Sigma|_U; U)}^{\|\cdot\|_r}$ where $U = \mathrm{supp}(a)$. -/
theorem cnd_length_rapidDecay_openSupport_approx {E : Twist G}
    {L : Quiver.Total G → ℝ} (hL : IsLengthFunction L) (hLcont : Continuous L)
    (hLcnd : IsGroupoidConditionallyNegDef L) (hrd : HasRapidDecay E L)
    (a : ReducedGroupoidCStar E) :
    a ∈ closure (sectionsSupportedIn E (openSupport a)) := by
  let k : ℕ → Quiver.Total G → ℂ := fun n γ ↦
    (Real.exp (-(1 / ((n : ℝ) + 1)) * L γ) : ℂ)
  have hkpd : ∀ n : ℕ, IsGroupoidPositiveDefinite (k n) := fun n ↦
    isGroupoidPositiveDefinite_exp_neg hLcnd (by positivity)
  have hkcont : ∀ n : ℕ, Continuous (k n) := fun n ↦
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hLcont))
  have hkbdd : ∀ (n : ℕ) (γ : Quiver.Total G), ‖k n γ‖ ≤ 1 := fun n γ ↦ by
    simp only [k, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    nlinarith [hL.nonneg γ, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hunif : ∀ K : Set (Quiver.Total G), IsCompact K →
      TendstoUniformlyOn k (fun _ ↦ (1 : ℂ)) atTop K :=
    exp_neg_tendstoUniformlyOn_one hL.nonneg hLcont
  have hmem_clos : ∀ n : ℕ,
      schurMultiplier E (k n) (hkpd n) (hkcont n) ⟨1, hkbdd n⟩ a ∈
        closure (sectionsSupportedIn E (openSupport a)) := fun n ↦ by
    let a_n := schurMultiplier E (k n) (hkpd n) (hkcont n) ⟨1, hkbdd n⟩ a
    have hsch : fourierCoeff a_n ∈ SchwartzSpace E L := by
      rw [schwartzSpace_def, mem_schwartzSpace_iff]
      intro p
      exact exp_schurMultiplier_mem_schwartzSobolev hLcnd hLcont hL.unit_zero (by positivity) p a
    have hsupp_sub : openSupport a_n ⊆ openSupport a := fun γ hγ ha0 ↦ by
      rw [mem_openSupport_iff, show a_n = schurMultiplier E (k n) (hkpd n) (hkcont n)
        ⟨1, hkbdd n⟩ a from rfl, fourierCoeff_schurMultiplier,
        VanishingAtInfinitySection.smulFun_apply, ha0, smul_zero] at hγ
      exact hγ rfl
    exact closure_mono (sectionsSupportedIn_mono hsupp_sub)
      (rapidDecay_schwartzSpace_openSupport_approx hL hLcont hrd hsch)
  exact isClosed_closure.mem_of_tendsto
    (schurMultiplier_net_tendsto E k hkpd hkcont hkbdd hunif a)
    (Filter.Eventually.of_forall hmem_clos)

end CNDLengthSupport

/-! ### Twist Invariance and Product Permanence (Weygandt, Proposition 4.2) -/

section ProductAndTwistPermanence

section BasicPullback

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]

omit [IsGroupoid G] [IsGroupoid H] in
private lemma fst_gunit (x : G) (y : H) :
    (⟨(gunit (x, y)).left.1, (gunit (x, y)).right.1, (gunit (x, y)).hom.1⟩ : Quiver.Total G) =
      gunit x := rfl

private lemma fst_ginv (p : Quiver.Total (G × H)) :
    (⟨(ginv p).left.1, (ginv p).right.1, (ginv p).hom.1⟩ : Quiver.Total G) =
      ginv ⟨p.left.1, p.right.1, p.hom.1⟩ := by
  rw [ginv_def, ginv_def]
  congr 1
  dsimp only
  symm
  apply IsIso.inv_eq_of_hom_inv_id
  exact congrArg Prod.fst (IsIso.hom_inv_id p.hom)

omit [IsGroupoid G] [IsGroupoid H] in
private lemma fst_gmul {p q : Quiver.Total (G × H)} (hpq : p.left = q.right) :
    (⟨(gmul p q hpq).left.1, (gmul p q hpq).right.1, (gmul p q hpq).hom.1⟩ : Quiver.Total G) =
      gmul ⟨p.left.1, p.right.1, p.hom.1⟩ ⟨q.left.1, q.right.1, q.hom.1⟩
        (congrArg Prod.fst hpq) := by
  rcases p with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨f₁, f₂⟩⟩
  rcases q with ⟨⟨z₁, w₁⟩, ⟨z₂, w₂⟩, ⟨g₁, g₂⟩⟩
  dsimp only at hpq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
  rw [gmul_mk, gmul_mk]
  rfl

/-- Pulling back a length function $L$ on $G$ along the first projection $G \times H \to G$ via
$\hat{L}(\gamma, \eta) = L(\gamma)$ yields a length function on $G \times H$. -/
theorem isLengthFunction_fst {L : Quiver.Total G → ℝ} (hL : IsLengthFunction L) :
    IsLengthFunction (fun p : Quiver.Total (G × H) ↦ L ⟨p.left.1, p.right.1, p.hom.1⟩) where
  nonneg p := hL.nonneg _
  unit_zero x := hL.unit_zero x.1
  symm p := by rw [fst_ginv, hL.symm]
  subadd p q hpq := by rw [fst_gmul hpq]; exact hL.subadd _ _ (congrArg Prod.fst hpq)

/-- Pulling back a conditionally negative definite function $\psi$ on $G$ along $G \times H \to G$
preserves conditional negative definiteness. -/
theorem isGroupoidConditionallyNegDef_fst {ψ : Quiver.Total G → ℝ}
    (hψ : IsGroupoidConditionallyNegDef ψ) :
    IsGroupoidConditionallyNegDef
      (fun p : Quiver.Total (G × H) ↦ ψ ⟨p.left.1, p.right.1, p.hom.1⟩) where
  symm p := by rw [fst_ginv, hψ.symm]
  cnd x n γ c hc := by
    let γ₁ : Fin n → SourceFiber G x.1 := fun i ↦
      ⟨⟨(γ i).1.left.1, (γ i).1.right.1, (γ i).1.hom.1⟩, congrArg Prod.fst (γ i).2⟩
    have hcnd := hψ.cnd x.1 n γ₁ c hc
    have hterm : ∀ i j : Fin n,
        ψ ⟨(gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])).left.1,
           (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])).right.1,
           (gmul (γ i).1 (ginv (γ j).1) (by rw [ginv_right, (γ i).2, (γ j).2])).hom.1⟩ =
          ψ (gmul (γ₁ i).1 (ginv (γ₁ j).1) (by rw [ginv_right, (γ₁ i).2, (γ₁ j).2])) :=
        fun i j ↦ by
      rw [fst_gmul]
      congr 1
      refine gmul_congr rfl (fst_ginv (γ j).1) _ _
    simp_rw [hterm]
    exact hcnd

omit [Category G] [IsGroupoid G] [Category H] [IsGroupoid H] in
/-- Continuity of the first-projection arrow map $(\gamma, \eta) \mapsto \gamma$. -/
theorem continuous_fst_total [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)] :
    Continuous (fun p : Quiver.Total (G × H) ↦
      (⟨p.left.1, p.right.1, p.hom.1⟩ : Quiver.Total G)) := by
  have heq : (fun p : Quiver.Total (G × H) ↦
      (⟨p.left.1, p.right.1, p.hom.1⟩ : Quiver.Total G)) =
      fun p ↦ (TauCeti.totalProdHomeomorph G H p).1 := by
    funext p
    rw [TauCeti.totalProdHomeomorph_apply]
  rw [heq]
  exact continuous_fst.comp (TauCeti.totalProdHomeomorph G H).continuous

/-- Pulling back a locally proper negative type function $\psi$ on $G$ along $G \times H \to G$
for a compact Hausdorff étale groupoid $H$ yields a locally proper negative type function on
$G \times H$ (Section 3.3 of Fuller--Karmakar). -/
theorem isLocallyProperNegativeType_fst [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)]
    [IsEtaleGroupoid G] [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]
    [TopologicalSpace H] [TopologicalSpace (Quiver.Total H)]
    [IsEtaleGroupoid H] [T2Space (Quiver.Total H)] [CompactSpace (Quiver.Total H)]
    {ψ : Quiver.Total G → ℝ} (hψ : IsLocallyProperNegativeType ψ) :
    IsLocallyProperNegativeType
      (fun p : Quiver.Total (G × H) ↦ ψ ⟨p.left.1, p.right.1, p.hom.1⟩) where
  continuous := hψ.continuous.comp continuous_fst_total
  unit_zero x := hψ.unit_zero x.1
  cnd := isGroupoidConditionallyNegDef_fst hψ.cnd
  locallyProper := by
    have : T2Space G := t2Space_obj
    have : T2Space H := t2Space_obj
    have : LocallyCompactSpace G := locallyCompactSpace_obj
    have : LocallyCompactSpace (Quiver.Total H) := inferInstance
    have : LocallyCompactSpace H := locallyCompactSpace_obj
    let f : Quiver.Total (G × H) → ℝ × (G × H) × (G × H) := fun p ↦
      (ψ ⟨p.left.1, p.right.1, p.hom.1⟩, p.left, p.right)
    change IsProperMap f
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨(hψ.continuous.comp continuous_fst_total).prodMk
      (continuous_source.prodMk continuous_target), fun C hCc ↦ ?_⟩
    let C_G : Set (ℝ × G × G) :=
      (fun q : ℝ × (G × H) × (G × H) ↦ (q.1, q.2.1.1, q.2.2.1)) '' C
    have hCG : IsCompact C_G := hCc.image
      (continuous_fst.prodMk ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    let K_G : Set (Quiver.Total G) := (fun γ : Quiver.Total G ↦ (ψ γ, γ.left, γ.right)) ⁻¹' C_G
    have hKG : IsCompact K_G := hψ.locallyProper.isCompact_preimage hCG
    let K_prod : Set (Quiver.Total (G × H)) :=
      (TauCeti.totalProdHomeomorph G H).symm '' (K_G ×ˢ Set.univ)
    have hKprod : IsCompact K_prod :=
      (hKG.prod isCompact_univ).image (TauCeti.totalProdHomeomorph G H).symm.continuous
    refine hKprod.of_isClosed_subset
      (hCc.isClosed.preimage ((hψ.continuous.comp continuous_fst_total).prodMk
        (continuous_source.prodMk continuous_target))) fun p hpC ↦ ?_
    refine ⟨TauCeti.totalProdHomeomorph G H p, ⟨?_, Set.mem_univ _⟩,
      (TauCeti.totalProdHomeomorph G H).symm_apply_apply p⟩
    rw [TauCeti.totalProdHomeomorph_apply]
    exact ⟨f p, hpC, rfl⟩

end BasicPullback

section TrivialTwistTools

variable {K : Type*} [Category K] [IsGroupoid K] [TopologicalSpace K]
  [TopologicalSpace (Quiver.Total K)] [IsEtaleGroupoid K]
  [T2Space (Quiver.Total K)] [LocallyCompactSpace (Quiver.Total K)]

private noncomputable def trivialLift (γ : Quiver.Total K) : (Twist.trivial K).Fiber γ :=
  ⟨(1, γ), rfl⟩

private noncomputable def trivialSectionCoord
    (f : ∀ γ : Quiver.Total K, LineFiber (Twist.trivial K) γ) (γ : Quiver.Total K) : ℂ :=
  LineFiber.coord (trivialLift γ) (f γ)

private lemma trivialLift_smul_eq {γ : Quiver.Total K} (S : (Twist.trivial K).Fiber γ) :
    S = ⟨(Twist.trivial K).smulCircle S.1.1 (trivialLift γ).1,
      ((Twist.trivial K).proj_smulCircle S.1.1 (trivialLift γ).1).trans (trivialLift γ).2⟩ :=
  Subtype.ext (Prod.ext (mul_one S.1.1).symm S.2)

private lemma trivialSectionCoord_continuous
    {f : ∀ γ : Quiver.Total K, LineFiber (Twist.trivial K) γ}
    (hf : IsContinuousSection (Twist.trivial K) f) : Continuous (trivialSectionCoord f) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  obtain ⟨B, S, hB, hγ₀B, hS, hproj⟩ := (Twist.trivial K).locallyTrivial γ₀
  have hcont := hf B S hB hS hproj
  have heq : ∀ δ : B, trivialSectionCoord f δ.1 =
      ((S δ).1 : ℂ) * LineFiber.coord ⟨S δ, hproj δ⟩ (f δ.1) := fun δ ↦ by
    have hcoord := LineFiber.coord_smulCircle (S δ).1 (trivialLift δ.1) (f δ.1)
    rw [← trivialLift_smul_eq ⟨S δ, hproj δ⟩] at hcoord
    rw [hcoord]
    have hmul : ((S δ).1 : ℂ) * star ((S δ).1 : ℂ) = 1 := by
      rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
        Circle.coe_one]
    rw [← mul_assoc, hmul, one_mul]; rfl
  have hcontB : Continuous (fun δ : B ↦ trivialSectionCoord f δ.1) := by
    rw [show (fun δ : B ↦ trivialSectionCoord f δ.1) = _ from funext heq]
    exact (continuous_subtype_val.comp (continuous_fst.comp hS)).mul hcont
  exact (hB.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨γ₀, hγ₀B⟩)).mp
    hcontB.continuousAt

private lemma continuous_trivialSection_of_continuous (h : Quiver.Total K → ℂ)
    (hh : Continuous h) :
    IsContinuousSection (Twist.trivial K) fun γ ↦ LineFiber.mk (h γ) (trivialLift γ) := by
  intro B S hB hS hproj
  have heq : (fun δ : B ↦ LineFiber.coord ⟨S δ, hproj δ⟩
      (LineFiber.mk (h δ.1) (trivialLift δ.1))) =
      fun δ : B ↦ star ((S δ).1 : ℂ) * h δ.1 := funext fun δ ↦ by
    rw [trivialLift_smul_eq ⟨S δ, hproj δ⟩, LineFiber.coord_smulCircle, LineFiber.coord_mk]
  rw [heq]
  exact (continuous_star.comp (continuous_subtype_val.comp (continuous_fst.comp hS))).mul
    (hh.comp continuous_subtype_val)

private noncomputable def absSection {E : Twist K} (g : CompactlySupportedSection E) :
    CompactlySupportedSection (Twist.trivial K) where
  toFun γ := LineFiber.mk (‖g γ‖ : ℂ) (trivialLift γ)
  continuous_toFun := continuous_trivialSection_of_continuous _
    (Complex.continuous_ofReal.comp g.continuous_toFun.continuous_norm)
  hasCompactSupport_toFun := by
    have hsupp : sectionSupport (Twist.trivial K)
        (fun γ ↦ LineFiber.mk (‖g γ‖ : ℂ) (trivialLift γ)) = sectionSupport E g.toFun := by
      simp only [sectionSupport_def, ne_eq]
      congr 1; ext γ
      simp only [Set.mem_ofPred_eq, ← norm_eq_zero, LineFiber.norm_mk,
        Complex.norm_real, Real.norm_eq_abs, abs_norm]
    rw [hsupp]; exact g.hasCompactSupport_toFun

private lemma norm_absSection_apply {E : Twist K} (g : CompactlySupportedSection E)
    (γ : Quiver.Total K) : ‖absSection g γ‖ = ‖g γ‖ := by
  change ‖LineFiber.mk (‖g γ‖ : ℂ) (trivialLift γ)‖ = ‖g γ‖
  rw [LineFiber.norm_mk, Complex.norm_real, Real.norm_eq_abs, abs_norm]

private lemma absSection_schwartzNorm_eq {E : Twist K} (L : Quiver.Total K → ℝ) (p : ℕ)
    (g : CompactlySupportedSection E) : (absSection g).schwartzNorm L p = g.schwartzNorm L p := by
  rw [CompactlySupportedSection.schwartzNorm_def, CompactlySupportedSection.schwartzNorm_def,
    CStarAlgebra.EtaleGroupoid.schwartzNorm_def, CStarAlgebra.EtaleGroupoid.schwartzNorm_def]
  refine congrArg Real.sqrt (congrArg sSup (congrArg Set.range (funext fun x ↦ ?_)))
  rw [schwartzSourceSum_def, schwartzSourceSum_def, schwartzRangeSum_def, schwartzRangeSum_def]
  simp only [CompactlySupportedSection.toVanishingAtInfinitySection_apply, norm_absSection_apply]

private lemma absSection_reducedNorm_ge {E : Twist K} (g : CompactlySupportedSection E) :
    g.reducedNorm ≤ (absSection g).reducedNorm := by
  classical
  rw [CompactlySupportedSection.reducedNorm_def]
  refine norm_le_of_forall_norm_fiberRepOfCStar_le
    (CompactlySupportedSection.reducedNorm_nonneg _) fun x ↦ ?_
  rw [fiberRepOfCStar_toReducedGroupoidCStar]
  refine ContinuousLinearMap.opNorm_le_bound _
    (CompactlySupportedSection.reducedNorm_nonneg _) fun ξ ↦ ?_
  have hmem : Memℓp (fun η : SourceFiber K x ↦
      LineFiber.mk (‖ξ η‖ : ℂ) (trivialLift η.1)) 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    exact ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)).congr fun η ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, LineFiber.norm_mk,
        Complex.norm_real, Real.norm_eq_abs, abs_norm]
  let absξ : FiberL2 (Twist.trivial K) x := ⟨_, hmem⟩
  have hnorm_absξ : ‖absξ‖ = ‖ξ‖ := by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hpos absξ; have h2 := lp.norm_rpow_eq_tsum hpos ξ
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have heq : ∑' η : SourceFiber K x, ‖absξ η‖ ^ 2 = ∑' η : SourceFiber K x, ‖ξ η‖ ^ 2 :=
      tsum_congr fun η ↦ by simp [absξ, LineFiber.norm_mk, Complex.norm_real]
    have hsq : ‖absξ‖ ^ 2 = ‖ξ‖ ^ 2 := by rw [h1, heq, ← h2]
    nlinarith [norm_nonneg absξ, norm_nonneg ξ]
  have hpt : ∀ γ : SourceFiber K x,
      ‖fiberRepCLM g x ξ γ‖ ≤ ‖fiberRepCLM (absSection g) x absξ γ‖ := fun γ ↦ by
    rw [fiberRepCLM_apply, fiberRepCLM_apply, fiberRepFun_def, fiberRepFun_def]
    let F := CompactlySupportedSection.rangeSupportFinset g γ.1.right ∪
      CompactlySupportedSection.rangeSupportFinset (absSection g) γ.1.right
    have hg_fun := fiberRepFun_eq_sum_of_subset g x ξ γ (F := F) Finset.subset_union_left
    have ha_fun :=
      fiberRepFun_eq_sum_of_subset (absSection g) x absξ γ (F := F) Finset.subset_union_right
    rw [fiberRepFun_def] at hg_fun ha_fun; rw [hg_fun, ha_fun]
    have htri : ‖∑ α ∈ F, LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
        (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (g α.1)
          (ξ ⟨gmul (ginv α.1) γ.1 (by rw [ginv_left]; exact α.2),
            by rw [gmul_left]; exact γ.2⟩))‖ ≤
        ∑ α ∈ F, ‖g α.1‖ *
          ‖ξ ⟨gmul (ginv α.1) γ.1 (by rw [ginv_left]; exact α.2),
            by rw [gmul_left]; exact γ.2⟩‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ by
        rw [LineFiber.norm_fiberCast, LineFiber.norm_fiberMul])
    have hsum_mk : (∑ α ∈ F, LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
        (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) ((absSection g) α.1)
          (absξ ⟨gmul (ginv α.1) γ.1 (by rw [ginv_left]; exact α.2),
            by rw [gmul_left]; exact γ.2⟩))) =
        LineFiber.mk ((∑ α ∈ F, ‖g α.1‖ *
          ‖ξ ⟨gmul (ginv α.1) γ.1 (by rw [ginv_left]; exact α.2),
            by rw [gmul_left]; exact γ.2⟩‖ : ℝ) : ℂ) (trivialLift γ.1) := by
      have hterm : ∀ α ∈ F, LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
          (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) ((absSection g) α.1)
            (absξ ⟨gmul (ginv α.1) γ.1 (by rw [ginv_left]; exact α.2),
              by rw [gmul_left]; exact γ.2⟩)) =
          LineFiber.mk ((‖g α.1‖ *
            ‖ξ ⟨gmul (ginv α.1) γ.1 (by rw [ginv_left]; exact α.2),
              by rw [gmul_left]; exact γ.2⟩‖ : ℝ) : ℂ) (trivialLift γ.1) := fun α _ ↦ by
        change LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
            (LineFiber.fiberMul (by rw [gmul_right, ginv_right])
              (LineFiber.mk (‖g α.1‖ : ℂ) (trivialLift α.1))
              (LineFiber.mk (‖ξ _‖ : ℂ) (trivialLift _))) = _
        rw [LineFiber.fiberMul_mk, LineFiber.fiberCast_mk, ← Complex.ofReal_mul]
        congr 1; exact Subtype.ext (Prod.ext (one_mul (1 : Circle)) (gmul_gmul_ginv_left α.2))
      rw [Finset.sum_congr rfl hterm]
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, LineFiber.mk_add_mk,
          ← Complex.ofReal_add]
    rw [hsum_mk, LineFiber.norm_mk, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact htri
  have hnorm_le : ‖fiberRepCLM g x ξ‖ ≤ ‖fiberRepCLM (absSection g) x absξ‖ := by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hpos (fiberRepCLM g x ξ)
    have h2 := lp.norm_rpow_eq_tsum hpos (fiberRepCLM (absSection g) x absξ)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
    have hsum1 : Summable fun γ : SourceFiber K x ↦ ‖fiberRepCLM g x ξ γ‖ ^ 2 :=
      ((lp.memℓp (fiberRepCLM g x ξ)).summable hpos).congr fun _ ↦ by simp
    have hsum2 : Summable fun γ : SourceFiber K x ↦
        ‖fiberRepCLM (absSection g) x absξ γ‖ ^ 2 :=
      ((lp.memℓp (fiberRepCLM (absSection g) x absξ)).summable hpos).congr fun _ ↦ by simp
    have htsum := hsum1.tsum_le_tsum
      (fun γ ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hpt γ)) hsum2
    rw [← h1, ← h2] at htsum
    nlinarith [norm_nonneg (fiberRepCLM g x ξ), norm_nonneg (fiberRepCLM (absSection g) x absξ)]
  calc ‖fiberRepCLM g x ξ‖
      ≤ ‖fiberRepCLM (absSection g) x absξ‖ := hnorm_le
    _ ≤ ‖fiberRepCLM (absSection g) x‖ * ‖absξ‖ := (fiberRepCLM (absSection g) x).le_opNorm absξ
    _ = ‖fiberRepOfCStar (Twist.trivial K) x
          (toReducedGroupoidCStar (Twist.trivial K) (absSection g))‖ * ‖ξ‖ := by
        rw [fiberRepOfCStar_toReducedGroupoidCStar, hnorm_absξ]
    _ ≤ (absSection g).reducedNorm * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right
          (norm_fiberRepOfCStar_le x (toReducedGroupoidCStar (Twist.trivial K) (absSection g)))
          (norm_nonneg ξ)

/-- **Twist invariance of rapid decay**: if the trivial twist `Twist.trivial G` has the rapid
decay property with respect to $L$, then every twist `E : Twist G` has the rapid decay property
with respect to $L$. -/
theorem hasRapidDecay_of_trivialTwist {E : Twist K} {L : Quiver.Total K → ℝ}
    (hrd : HasRapidDecay (Twist.trivial K) L) : HasRapidDecay E L := by
  obtain ⟨c, p, hc, hp, hrd_triv⟩ := hrd
  refine ⟨c, p, hc, hp, fun g ↦ ?_⟩
  calc g.reducedNorm
      ≤ (absSection g).reducedNorm := absSection_reducedNorm_ge g
    _ ≤ c * (absSection g).schwartzNorm L p := hrd_triv (absSection g)
    _ = c * g.schwartzNorm L p := by rw [absSection_schwartzNorm_eq]

end TrivialTwistTools

section ProdArrowTools

/-- Product arrow space `Quiver.Total (G × H)` is locally compact whenever the factors are. -/
theorem locallyCompactSpace_total_prod {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [LocallyCompactSpace (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total H)] :
    LocallyCompactSpace (Quiver.Total (G × H)) :=
  (TauCeti.totalProdHomeomorph G H).isClosedEmbedding.locallyCompactSpace

private noncomputable def prodArrow {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (γ : Quiver.Total G) (η : Quiver.Total H) : Quiver.Total (G × H) :=
  (TauCeti.totalProdHomeomorph G H).symm (γ, η)

private lemma prodArrow_apply {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (γ : Quiver.Total G) (η : Quiver.Total H) :
    prodArrow γ η = ⟨(γ.left, η.left), (γ.right, η.right), (γ.hom, η.hom)⟩ :=
  TauCeti.totalProdHomeomorph_symm_apply (γ, η)

private lemma prodArrow_left {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (γ : Quiver.Total G) (η : Quiver.Total H) :
    (prodArrow γ η).left = (γ.left, η.left) := by
  rw [prodArrow_apply]

private lemma prodArrow_right {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (γ : Quiver.Total G) (η : Quiver.Total H) :
    (prodArrow γ η).right = (γ.right, η.right) := by
  rw [prodArrow_apply]

private lemma continuous_prodArrow_left {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (η₀ : Quiver.Total H) :
    Continuous (fun γ : Quiver.Total G ↦ prodArrow γ η₀) :=
  (TauCeti.totalProdHomeomorph G H).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

private lemma prodArrow_ginv {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    (γ : Quiver.Total G) (η : Quiver.Total H) :
    ginv (prodArrow γ η) = prodArrow (ginv γ) (ginv η) := by
  rcases γ with ⟨x₁, y₁, f₁⟩; rcases η with ⟨x₂, y₂, f₂⟩
  rw [prodArrow_apply, ginv_def, ginv_def, ginv_def, prodArrow_apply]
  dsimp only; congr 1
  apply IsIso.inv_eq_of_hom_inv_id
  exact Prod.ext (IsIso.hom_inv_id f₁) (IsIso.hom_inv_id f₂)

private lemma prodArrow_gmul {G H : Type*} [Category G] [Category H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    {α γ : Quiver.Total G} {β η : Quiver.Total H}
    (h1 : α.left = γ.right) (h2 : β.left = η.right)
    (h : (prodArrow α β).left = (prodArrow γ η).right) :
    gmul (prodArrow α β) (prodArrow γ η) h =
      prodArrow (gmul α γ h1) (gmul β η h2) := by
  rcases α with ⟨x₁, y₁, f₁⟩
  rcases γ with ⟨x₂, y₂, f₂⟩
  rcases β with ⟨u₁, v₁, g₁⟩
  rcases η with ⟨u₂, v₂, g₂⟩
  dsimp only at h1 h2
  subst h1 h2
  simp only [prodArrow_apply, gmul_mk]
  rfl

end ProdArrowTools

section WeygandtProduct

variable {G H : Type*} [Category G] [IsGroupoid G] [Category H] [IsGroupoid H]
  [TopologicalSpace G] [TopologicalSpace (Quiver.Total G)] [IsEtaleGroupoid G]
  [T2Space (Quiver.Total G)] [LocallyCompactSpace (Quiver.Total G)]
  [TopologicalSpace H] [TopologicalSpace (Quiver.Total H)] [IsEtaleGroupoid H]
  [T2Space (Quiver.Total H)] [LocallyCompactSpace (Quiver.Total H)]
  [LocallyCompactSpace (Quiver.Total (G × H))]

private noncomputable def sectionSlice (F : CompactlySupportedSection (Twist.trivial (G × H)))
    (β₀ : Quiver.Total H) : CompactlySupportedSection (Twist.trivial G) where
  toFun α := LineFiber.mk (trivialSectionCoord F (prodArrow α β₀)) (trivialLift α)
  continuous_toFun := continuous_trivialSection_of_continuous _
    ((trivialSectionCoord_continuous F.continuous_toFun).comp (continuous_prodArrow_left β₀))
  hasCompactSupport_toFun := by
    let K_G : Set (Quiver.Total G) :=
      Prod.fst '' ((TauCeti.totalProdHomeomorph G H) ''
        sectionSupport (Twist.trivial (G × H)) F.toFun)
    have hK_G : IsCompact K_G :=
      (F.hasCompactSupport_toFun.image (TauCeti.totalProdHomeomorph G H).continuous).image
        continuous_fst
    have hsub : sectionSupport (Twist.trivial G)
        (fun α ↦ LineFiber.mk (trivialSectionCoord F (prodArrow α β₀)) (trivialLift α)) ⊆
        K_G := by
      refine closure_minimal (fun α hα ↦ ?_) hK_G.isClosed
      have hF_ne : F (prodArrow α β₀) ≠ 0 := fun hF0 ↦ hα <| by
        change LineFiber.mk (trivialSectionCoord F (prodArrow α β₀)) (trivialLift α) = 0
        rw [trivialSectionCoord, hF0, LineFiber.coord_zero, LineFiber.mk_zero]
      refine ⟨(α, β₀), ⟨prodArrow α β₀, subset_closure hF_ne, ?_⟩, rfl⟩
      exact (TauCeti.totalProdHomeomorph G H).apply_symm_apply (α, β₀)
    exact hK_G.of_isClosed_subset isClosed_closure hsub

omit [LocallyCompactSpace (Quiver.Total H)] in
private lemma sectionSlice_apply (F : CompactlySupportedSection (Twist.trivial (G × H)))
    (β₀ : Quiver.Total H) (α : Quiver.Total G) :
    sectionSlice F β₀ α = LineFiber.mk (trivialSectionCoord F (prodArrow α β₀)) (trivialLift α) :=
  rfl

omit [LocallyCompactSpace (Quiver.Total H)] in
private lemma sectionSlice_schwartzNorm_le
    (F : CompactlySupportedSection (Twist.trivial (G × H))) (L : Quiver.Total G → ℝ)
    (p : ℕ) (hLcont : Continuous L) (β₀ : Quiver.Total H) :
    (sectionSlice F β₀).schwartzNorm L p ≤
      F.schwartzNorm (fun q : Quiver.Total (G × H) ↦ L ⟨q.left.1, q.right.1, q.hom.1⟩) p := by
  let L_prod : Quiver.Total (G × H) → ℝ := fun q ↦ L ⟨q.left.1, q.right.1, q.hom.1⟩
  have hF_fin : HasFiniteSchwartzNorm (Twist.trivial (G × H)) L_prod p
      F.toVanishingAtInfinitySection :=
    F.hasFiniteSchwartzNorm (hLcont.comp continuous_fst_total) p
  rw [CompactlySupportedSection.schwartzNorm_def, CompactlySupportedSection.schwartzNorm_def]
  refine schwartzNorm_le_of_forall_fiberNorm_le (schwartzNorm_nonneg _ _ _ _) fun z ↦ ?_
  have hnorm_pt : ∀ α : Quiver.Total G, ‖sectionSlice F β₀ α‖ = ‖F (prodArrow α β₀)‖ := by
    intro α
    rw [sectionSlice_apply, LineFiber.norm_mk, trivialSectionCoord]
    conv_rhs => rw [← LineFiber.mk_coord (trivialLift (prodArrow α β₀)) (F (prodArrow α β₀)),
      LineFiber.norm_mk]
  have hL_pt : ∀ α : Quiver.Total G, L_prod (prodArrow α β₀) = L α := fun α ↦ by
    simp [L_prod, prodArrow_apply]
  have hs : schwartzSourceSum (Twist.trivial G) L p
      (sectionSlice F β₀).toVanishingAtInfinitySection z ≤
      schwartzSourceSum (Twist.trivial (G × H)) L_prod p
        F.toVanishingAtInfinitySection (z, β₀.left) := by
    rw [schwartzSourceSum_def, schwartzSourceSum_def]
    let emb : SourceFiber G z → SourceFiber (G × H) (z, β₀.left) := fun α ↦
      ⟨prodArrow α.1 β₀, by rw [prodArrow_left, α.2]⟩
    have hemb_inj : Function.Injective emb := fun α₁ α₂ h ↦ Subtype.ext <| by
      have h1 := congrArg (fun q : SourceFiber (G × H) (z, β₀.left) ↦
        (TauCeti.totalProdHomeomorph G H q.1).1) h
      dsimp only [emb] at h1
      simp only [prodArrow, (TauCeti.totalProdHomeomorph G H).apply_symm_apply] at h1
      exact h1
    have hpt : ∀ α : SourceFiber G z,
        ‖(sectionSlice F β₀).toVanishingAtInfinitySection α.1‖ ^ 2 * (1 + L α.1) ^ (2 * p) =
          ‖F.toVanishingAtInfinitySection (emb α).1‖ ^ 2 *
            (1 + L_prod (emb α).1) ^ (2 * p) := fun α ↦ by simp [emb, hnorm_pt, hL_pt]
    simp_rw [hpt]
    exact ((hF_fin.1 (z, β₀.left)).comp_injective hemb_inj).tsum_le_tsum_of_inj emb hemb_inj
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
      (fun _ ↦ le_rfl) (hF_fin.1 (z, β₀.left))
  have hr : schwartzRangeSum (Twist.trivial G) L p
      (sectionSlice F β₀).toVanishingAtInfinitySection z ≤
      schwartzRangeSum (Twist.trivial (G × H)) L_prod p
        F.toVanishingAtInfinitySection (z, β₀.right) := by
    rw [schwartzRangeSum_def, schwartzRangeSum_def]
    let emb : RangeFiber G z → RangeFiber (G × H) (z, β₀.right) := fun α ↦
      ⟨prodArrow α.1 β₀, by rw [prodArrow_right, α.2]⟩
    have hemb_inj : Function.Injective emb := fun α₁ α₂ h ↦ Subtype.ext <| by
      have h1 := congrArg (fun q : RangeFiber (G × H) (z, β₀.right) ↦
        (TauCeti.totalProdHomeomorph G H q.1).1) h
      dsimp only [emb] at h1
      simp only [prodArrow, (TauCeti.totalProdHomeomorph G H).apply_symm_apply] at h1
      exact h1
    have hpt : ∀ α : RangeFiber G z,
        ‖(sectionSlice F β₀).toVanishingAtInfinitySection α.1‖ ^ 2 * (1 + L α.1) ^ (2 * p) =
          ‖F.toVanishingAtInfinitySection (emb α).1‖ ^ 2 *
            (1 + L_prod (emb α).1) ^ (2 * p) := fun α ↦ by simp [emb, hnorm_pt, hL_pt]
    simp_rw [hpt]
    exact ((hF_fin.2.1 (z, β₀.right)).comp_injective hemb_inj).tsum_le_tsum_of_inj emb hemb_inj
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) _))
      (fun _ ↦ le_rfl) (hF_fin.2.1 (z, β₀.right))
  have hs_le := schwartzFiberNorm_le_schwartzNorm hF_fin (z, β₀.left)
  rw [schwartzFiberNorm_def, Real.sqrt_le_iff] at hs_le
  have hr_le := schwartzFiberNorm_le_schwartzNorm hF_fin (z, β₀.right)
  rw [schwartzFiberNorm_def, Real.sqrt_le_iff] at hr_le
  rw [schwartzFiberNorm_def, Real.sqrt_le_iff]
  refine ⟨schwartzNorm_nonneg _ _ _ _, max_le ?_ ?_⟩
  · exact hs.trans ((le_max_left _ _).trans hs_le.2)
  · exact hr.trans ((le_max_right _ _).trans hr_le.2)

private noncomputable def sourceFiberProdEquiv (x : G) (y : H) :
    SourceFiber (G × H) (x, y) ≃ SourceFiber G x × SourceFiber H y where
  toFun q :=
    (⟨(TauCeti.totalProdHomeomorph G H q.1).1,
        by rw [TauCeti.totalProdHomeomorph_apply]; exact congrArg Prod.fst q.2⟩,
      ⟨(TauCeti.totalProdHomeomorph G H q.1).2,
        by rw [TauCeti.totalProdHomeomorph_apply]; exact congrArg Prod.snd q.2⟩)
  invFun p := ⟨prodArrow p.1.1 p.2.1, by rw [prodArrow_left, p.1.2, p.2.2]⟩
  left_inv q := Subtype.ext ((TauCeti.totalProdHomeomorph G H).symm_apply_apply q.1)
  right_inv p := by
    ext1 <;> apply Subtype.ext <;> simp [prodArrow]

private noncomputable def fiberL2Slice {x : G} {y : H}
    (ξ : FiberL2 (Twist.trivial (G × H)) (x, y)) (η : SourceFiber H y) :
    FiberL2 (Twist.trivial G) x := by
  refine ⟨fun γ ↦ LineFiber.mk
    (LineFiber.coord (trivialLift ((sourceFiberProdEquiv x y).symm (γ, η)).1)
      (ξ ((sourceFiberProdEquiv x y).symm (γ, η))))
    (trivialLift γ.1), ?_⟩
  change Memℓp _ 2
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  have hsum : Summable fun q : SourceFiber (G × H) (x, y) ↦ ‖ξ q‖ ^ 2 :=
    ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ENNReal).toReal)).congr fun _ ↦ by simp
  have hinj : Function.Injective (fun γ : SourceFiber G x ↦
      (sourceFiberProdEquiv x y).symm (γ, η)) := fun _ _ h ↦
    (Prod.mk.inj ((sourceFiberProdEquiv x y).symm.injective h)).1
  have hcomp := hsum.comp_injective hinj
  exact hcomp.congr fun γ ↦ by
    simp only [Function.comp_apply, ENNReal.toReal_ofNat, Real.rpow_two, LineFiber.norm_mk]
    conv_lhs => rw [← LineFiber.mk_coord (trivialLift _) (ξ _), LineFiber.norm_mk]

omit [LocallyCompactSpace (Quiver.Total H)] in
private lemma fiberL2Slice_apply {x : G} {y : H}
    (ξ : FiberL2 (Twist.trivial (G × H)) (x, y)) (η : SourceFiber H y) (γ : SourceFiber G x) :
    fiberL2Slice ξ η γ = LineFiber.mk
      (LineFiber.coord (trivialLift ((sourceFiberProdEquiv x y).symm (γ, η)).1)
        (ξ ((sourceFiberProdEquiv x y).symm (γ, η))))
      (trivialLift γ.1) :=
  rfl

omit [LocallyCompactSpace (Quiver.Total H)] in
private lemma sum_norm_sq_fiberL2Slice {x : G} {y : H} [Fintype (SourceFiber H y)]
    (ξ : FiberL2 (Twist.trivial (G × H)) (x, y)) :
    ∑ η : SourceFiber H y, ‖fiberL2Slice ξ η‖ ^ 2 = ‖ξ‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hnorm_slice : ∀ η : SourceFiber H y,
      ‖fiberL2Slice ξ η‖ ^ 2 = ∑' γ : SourceFiber G x,
        ‖ξ ((sourceFiberProdEquiv x y).symm (γ, η))‖ ^ 2 := fun η ↦ by
    have h1 := lp.norm_rpow_eq_tsum hpos (fiberL2Slice ξ η)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
    rw [h1]
    refine tsum_congr fun γ ↦ ?_
    rw [fiberL2Slice_apply, LineFiber.norm_mk]
    conv_rhs => rw [← LineFiber.mk_coord (trivialLift _) (ξ _), LineFiber.norm_mk]
  simp_rw [hnorm_slice]
  have hsum_0 : Summable fun q : SourceFiber (G × H) (x, y) ↦ ‖ξ q‖ ^ 2 :=
    ((lp.memℓp ξ).summable hpos).congr fun _ ↦ by simp
  have hsum_prod : Summable fun p : SourceFiber G x × SourceFiber H y ↦
      ‖ξ ((sourceFiberProdEquiv x y).symm p)‖ ^ 2 :=
    hsum_0.comp_injective (sourceFiberProdEquiv x y).symm.injective
  have hcomp : ∀ η : SourceFiber H y,
      Summable fun γ : SourceFiber G x ↦ ‖ξ ((sourceFiberProdEquiv x y).symm (γ, η))‖ ^ 2 :=
    fun η ↦ hsum_prod.comp_injective fun γ₁ γ₂ h ↦ (Prod.mk.inj h).1
  have htsum_eq :
      (∑ η : SourceFiber H y,
        ∑' γ : SourceFiber G x, ‖ξ ((sourceFiberProdEquiv x y).symm (γ, η))‖ ^ 2) =
      ∑' p : SourceFiber G x × SourceFiber H y, ‖ξ ((sourceFiberProdEquiv x y).symm p)‖ ^ 2 := by
    calc (∑ η : SourceFiber H y,
          ∑' γ : SourceFiber G x, ‖ξ ((sourceFiberProdEquiv x y).symm (γ, η))‖ ^ 2)
        = ∑' γ : SourceFiber G x, ∑ η : SourceFiber H y,
            ‖ξ ((sourceFiberProdEquiv x y).symm (γ, η))‖ ^ 2 :=
          (Summable.tsum_finsetSum (fun η _ ↦ hcomp η)).symm
      _ = ∑' γ : SourceFiber G x, ∑' η : SourceFiber H y,
            ‖ξ ((sourceFiberProdEquiv x y).symm (γ, η))‖ ^ 2 := by
          refine tsum_congr fun γ ↦ (tsum_fintype _).symm
      _ = ∑' p : SourceFiber G x × SourceFiber H y,
            ‖ξ ((sourceFiberProdEquiv x y).symm p)‖ ^ 2 := hsum_prod.tsum_prod.symm
  have h2 := lp.norm_rpow_eq_tsum hpos ξ
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
  rw [htsum_eq, (sourceFiberProdEquiv x y).symm.tsum_eq fun q ↦ ‖ξ q‖ ^ 2, ← h2]

omit [LocallyCompactSpace (Quiver.Total H)] in
/-- **Weygandt Proposition 4.2 (rapid decay permanence under compact étale products)**:
if $G$ has the rapid decay property with respect to $L$ (for the trivial twist, or any twist)
and $H$ is a compact Hausdorff étale groupoid, then $G \times H$ has the rapid decay property
with respect to $\hat{L}(\gamma, \eta) = L(\gamma)$ for every twist $E'$ over $G \times H$. -/
theorem hasRapidDecay_prod_of_compactSpace [CompactSpace (Quiver.Total H)]
    {L : Quiver.Total G → ℝ} (hLcont : Continuous L) (hrd : HasRapidDecay (Twist.trivial G) L)
    (E' : Twist (G × H)) :
    HasRapidDecay E' (fun q : Quiver.Total (G × H) ↦ L ⟨q.left.1, q.right.1, q.hom.1⟩) := by
  classical
  refine hasRapidDecay_of_trivialTwist (E := E') ?_
  let L_prod : Quiver.Total (G × H) → ℝ := fun q ↦ L ⟨q.left.1, q.right.1, q.hom.1⟩
  obtain ⟨c, p, hc, hp, hrd_G⟩ := hrd
  obtain ⟨N_H, hNH1, hNH⟩ := exists_ncard_inter_fiber_le
    (isCompact_univ : IsCompact (Set.univ : Set (Quiver.Total H)))
  refine ⟨c * (N_H : ℝ), p, mul_pos hc (by positivity), hp, fun F ↦ ?_⟩
  rw [CompactlySupportedSection.reducedNorm_def]
  refine norm_le_of_forall_norm_fiberRepOfCStar_le
    (mul_nonneg (mul_nonneg hc.le (by positivity)) (F.schwartzNorm_nonneg L_prod p))
    fun xy ↦ ?_
  rcases xy with ⟨x, y⟩
  rw [fiberRepOfCStar_toReducedGroupoidCStar]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hc.le (by positivity)) (F.schwartzNorm_nonneg L_prod p))
    fun ξ ↦ ?_
  have hfin_set : (sourceFiber H y).Finite := by
    simpa [Set.univ_inter] using (hNH y).1
  have hfin_src : Finite (SourceFiber H y) := hfin_set.to_subtype
  let _ : Fintype (SourceFiber H y) := Fintype.ofFinite (SourceFiber H y)
  have hcard_le : (Fintype.card (SourceFiber H y) : ℝ) ≤ (N_H : ℝ) := by
    rw [Nat.cast_le, ← Nat.card_eq_fintype_card]
    change Nat.card (sourceFiber H y) ≤ N_H
    rw [Nat.card_coe_set_eq (sourceFiber H y)]
    simpa [Set.univ_inter] using (hNH y).2.1
  set w := fiberRepCLM F (x, y) ξ
  suffices hinner : ‖⟪w, w⟫_ℂ‖ ≤
      (c * (N_H : ℝ) * F.schwartzNorm L_prod p) * ‖w‖ * ‖ξ‖ by
    have hnorm_w : ‖⟪w, w⟫_ℂ‖ = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖((‖w‖ : ℝ) : ℂ) ^ 2‖ = ‖w‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_w] at hinner
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]
      exact mul_nonneg (mul_nonneg (mul_nonneg hc.le (by positivity))
        (F.schwartzNorm_nonneg L_prod p)) (norm_nonneg ξ)
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      nlinarith
  have hsplit : ∀ ζ : FiberL2 (Twist.trivial (G × H)) (x, y),
      ⟪ζ, fiberRepCLM F (x, y) ξ⟫_ℂ =
        ∑ η' : SourceFiber H y, ∑ η : SourceFiber H y,
          ⟪fiberL2Slice ζ η',
            fiberRepCLM
              (sectionSlice F (gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])))
              x (fiberL2Slice ξ η)⟫_ℂ := by
    intro ζ
    have hinner_eq : ⟪ζ, fiberRepCLM F (x, y) ξ⟫_ℂ =
        ∑' q : SourceFiber (G × H) (x, y), ⟪ζ q, fiberRepCLM F (x, y) ξ q⟫_ℂ :=
      lp.inner_eq_tsum ζ _
    rw [hinner_eq, ← (sourceFiberProdEquiv x y).symm.tsum_eq]
    have hsumm_p : Summable fun q : SourceFiber (G × H) (x, y) ↦
        ⟪ζ q, fiberRepCLM F (x, y) ξ q⟫_ℂ := lp.summable_inner ζ _
    have hsumm_prod : Summable fun p : SourceFiber G x × SourceFiber H y ↦
        ⟪ζ ((sourceFiberProdEquiv x y).symm p),
          fiberRepCLM F (x, y) ξ ((sourceFiberProdEquiv x y).symm p)⟫_ℂ :=
      hsumm_p.comp_injective (sourceFiberProdEquiv x y).symm.injective
    have htsum_swap : (∑' p : SourceFiber G x × SourceFiber H y,
        ⟪ζ ((sourceFiberProdEquiv x y).symm p),
          fiberRepCLM F (x, y) ξ ((sourceFiberProdEquiv x y).symm p)⟫_ℂ) =
        ∑ η' : SourceFiber H y, ∑' γ' : SourceFiber G x,
          ⟪ζ ((sourceFiberProdEquiv x y).symm (γ', η')),
            fiberRepCLM F (x, y) ξ ((sourceFiberProdEquiv x y).symm (γ', η'))⟫_ℂ := by
      rw [hsumm_prod.tsum_prod]
      simp_rw [tsum_fintype]
      exact Summable.tsum_finsetSum fun η' _ ↦
        hsumm_prod.comp_injective fun γ₁ γ₂ h ↦ (Prod.mk.inj h).1
    rw [htsum_swap]
    refine Finset.sum_congr rfl fun η' _ ↦ ?_
    have h_inner_sum : (∑ η : SourceFiber H y,
        ⟪fiberL2Slice ζ η',
          fiberRepCLM (sectionSlice F (gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])))
            x (fiberL2Slice ξ η)⟫_ℂ) =
        ∑' γ' : SourceFiber G x, ∑ η : SourceFiber H y,
          ⟪fiberL2Slice ζ η' γ',
            fiberRepCLM (sectionSlice F (gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])))
              x (fiberL2Slice ξ η) γ'⟫_ℂ := by
      simp_rw [lp.inner_eq_tsum]
      exact (Summable.tsum_finsetSum fun η _ ↦ lp.summable_inner _ _).symm
    rw [h_inner_sum]
    refine tsum_congr fun γ' ↦ ?_
    let q : SourceFiber (G × H) (x, y) := (sourceFiberProdEquiv x y).symm (γ', η')
    have hq_val : q.1 = prodArrow γ'.1 η'.1 := rfl
    have hq_r : q.1.right = (γ'.1.right, η'.1.right) := by rw [hq_val, prodArrow_right]
    let eH : SourceFiber H y ≃ RangeFiber H η'.1.right :=
      (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp [η'.2]).trans
        (sourceFiberEquivRangeFiberOfArrow η'.1)
    have heH_apply : ∀ η : SourceFiber H y,
        (eH η).1 = gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2]) := fun η ↦
      sourceFiberEquivRangeFiberOfArrow_apply η'.1 ⟨η.1, by simp [η'.2, η.2]⟩
    have heH_symm_apply : ∀ β : RangeFiber H η'.1.right,
        (eH.symm β).1 = gmul (ginv β.1) η'.1 (by rw [ginv_left]; exact β.2) := fun β ↦
      sourceFiberEquivRangeFiberOfArrow_symm_apply η'.1 β
    let FG : Finset (RangeFiber G γ'.1.right) :=
      (CompactlySupportedSection.rangeSupportFinset F q.1.right).image
        (fun α_prod ↦ ⟨(TauCeti.totalProdHomeomorph G H α_prod.1).1, by
          have := congrArg Prod.fst α_prod.2
          rw [TauCeti.totalProdHomeomorph_apply]
          simpa [hq_r] using this⟩) ∪
      Finset.univ.biUnion fun η : SourceFiber H y ↦
        CompactlySupportedSection.rangeSupportFinset (sectionSlice F (eH η).1) γ'.1.right
    let F_prod : Finset (RangeFiber (G × H) q.1.right) :=
      (FG ×ˢ (Finset.univ : Finset (SourceFiber H y))).image
        fun p ↦ ⟨prodArrow p.1.1 (eH p.2).1, by
          rw [prodArrow_right, p.1.2, (eH p.2).2, hq_r]⟩
    have hsub_F : CompactlySupportedSection.rangeSupportFinset F q.1.right ⊆ F_prod := by
      intro α_prod hα
      dsimp only [F_prod]
      rw [Finset.mem_image]
      let αG : RangeFiber G γ'.1.right :=
        ⟨(TauCeti.totalProdHomeomorph G H α_prod.1).1, by
          have := congrArg Prod.fst α_prod.2
          rw [TauCeti.totalProdHomeomorph_apply]
          simpa [hq_r] using this⟩
      let βH : RangeFiber H η'.1.right :=
        ⟨(TauCeti.totalProdHomeomorph G H α_prod.1).2, by
          have := congrArg Prod.snd α_prod.2
          rw [TauCeti.totalProdHomeomorph_apply]
          simpa [hq_r] using this⟩
      refine ⟨(αG, eH.symm βH), Finset.mem_product.mpr ⟨Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨α_prod, hα, rfl⟩), Finset.mem_univ _⟩, Subtype.ext ?_⟩
      change prodArrow αG.1 (eH (eH.symm βH)).1 = α_prod.1
      rw [Equiv.apply_symm_apply]
      exact (TauCeti.totalProdHomeomorph G H).symm_apply_apply α_prod.1
    have hrep_F : fiberRepCLM F (x, y) ξ q =
        ∑ p ∈ FG ×ˢ (Finset.univ : Finset (SourceFiber H y)),
          LineFiber.fiberCast
            (gmul_gmul_ginv_left (by rw [prodArrow_right, p.1.2, (eH p.2).2, hq_r]))
            (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (F (prodArrow p.1.1 (eH p.2).1))
              (ξ ⟨gmul (ginv (prodArrow p.1.1 (eH p.2).1)) q.1
                (by rw [ginv_left, prodArrow_right, p.1.2, (eH p.2).2, hq_r]),
                by rw [gmul_left]; exact q.2⟩)) := by
      rw [fiberRepCLM_apply,
        fiberRepFun_eq_sum_of_subset F (x, y) ξ q (F := F_prod) hsub_F]
      dsimp only [F_prod]
      rw [Finset.sum_image]
      · intro a _ b _ hab
        have h1 := congrArg (fun r : RangeFiber (G × H) q.1.right ↦
          TauCeti.totalProdHomeomorph G H r.1) hab
        dsimp only at h1
        rw [prodArrow, prodArrow, (TauCeti.totalProdHomeomorph G H).apply_symm_apply,
          (TauCeti.totalProdHomeomorph G H).apply_symm_apply] at h1
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h1))
          (eH.injective (Subtype.ext (congrArg Prod.snd h1)))
    have hcoord_term : ∀ (α : RangeFiber G γ'.1.right) (η : SourceFiber H y),
        LineFiber.coord (trivialLift q.1)
          (LineFiber.fiberCast
            (gmul_gmul_ginv_left (by rw [prodArrow_right, α.2, (eH η).2, hq_r]))
            (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (F (prodArrow α.1 (eH η).1))
              (ξ ⟨gmul (ginv (prodArrow α.1 (eH η).1)) q.1
                (by rw [ginv_left, prodArrow_right, α.2, (eH η).2, hq_r]),
                by rw [gmul_left]; exact q.2⟩))) =
        LineFiber.coord (trivialLift γ'.1)
          (LineFiber.fiberCast (gmul_gmul_ginv_left α.2)
            (LineFiber.fiberMul (by rw [gmul_right, ginv_right]) (sectionSlice F (eH η).1 α.1)
              (fiberL2Slice ξ η ⟨gmul (ginv α.1) γ'.1 (by rw [ginv_left]; exact α.2),
                by rw [gmul_left]; exact γ'.2⟩))) := fun α η ↦ by
      let γ₂ : Quiver.Total G := gmul (ginv α.1) γ'.1 (by rw [ginv_left]; exact α.2)
      let γ₂_src : SourceFiber G x := ⟨γ₂, by rw [gmul_left]; exact γ'.2⟩
      have harg_prod : gmul (ginv (prodArrow α.1 (eH η).1)) q.1
          (by rw [ginv_left, prodArrow_right, α.2, (eH η).2, hq_r]) = prodArrow γ₂ η.1 := by
        calc gmul (ginv (prodArrow α.1 (eH η).1)) q.1
              (by rw [ginv_left, prodArrow_right, α.2, (eH η).2, hq_r])
            = gmul (prodArrow (ginv α.1) (ginv (eH η).1)) (prodArrow γ'.1 η'.1)
                (by rw [prodArrow_left, prodArrow_right, ginv_left, ginv_left, α.2, (eH η).2]) :=
              gmul_congr (prodArrow_ginv α.1 (eH η).1) hq_val _ _
          _ = prodArrow γ₂ (gmul (ginv (eH η).1) η'.1 (by rw [ginv_left]; exact (eH η).2)) :=
              prodArrow_gmul (by rw [ginv_left]; exact α.2) (by rw [ginv_left]; exact (eH η).2)
                (by rw [prodArrow_left, prodArrow_right, ginv_left, ginv_left, α.2, (eH η).2])
          _ = prodArrow γ₂ η.1 := by
              congr 1
              rw [← heH_symm_apply (eH η)]
              exact congrArg Subtype.val (eH.left_inv η)
      let ξ_arg : SourceFiber (G × H) (x, y) :=
        ⟨gmul (ginv (prodArrow α.1 (eH η).1)) q.1
          (by rw [ginv_left, prodArrow_right, α.2, (eH η).2, hq_r]),
          by rw [gmul_left]; exact q.2⟩
      let σF := trivialLift (prodArrow α.1 (eH η).1)
      let σξ := trivialLift ξ_arg.1
      have hsub_ξ : ξ_arg = (sourceFiberProdEquiv x y).symm (γ₂_src, η) := Subtype.ext harg_prod
      have hcoord_ξ : LineFiber.coord σξ (ξ ξ_arg) =
          LineFiber.coord (trivialLift ((sourceFiberProdEquiv x y).symm (γ₂_src, η)).1)
            (ξ ((sourceFiberProdEquiv x y).symm (γ₂_src, η))) :=
        congrArg (fun r : SourceFiber (G × H) (x, y) ↦
          LineFiber.coord (trivialLift r.1) (ξ r)) hsub_ξ
      have hF_mk : F (prodArrow α.1 (eH η).1) =
          LineFiber.mk (trivialSectionCoord F (prodArrow α.1 (eH η).1)) σF :=
        (LineFiber.mk_coord σF _).symm
      have hξ_mk : ξ ξ_arg = LineFiber.mk (LineFiber.coord σξ (ξ ξ_arg)) σξ :=
        (LineFiber.mk_coord σξ _).symm
      rw [hF_mk]
      change LineFiber.coord (trivialLift q.1)
          (LineFiber.fiberCast
            (gmul_gmul_ginv_left (by rw [prodArrow_right, α.2, (eH η).2, hq_r]))
            (LineFiber.fiberMul (by rw [gmul_right, ginv_right])
              (LineFiber.mk (trivialSectionCoord F (prodArrow α.1 (eH η).1)) σF)
              (ξ ξ_arg))) = _
      rw [hξ_mk, LineFiber.fiberMul_mk, LineFiber.fiberCast_mk]
      have hL_lift : ∀ h1 h2, (⟨(Twist.trivial (G × H)).mul σF.1 σξ.1 h1, h2⟩ :
          (Twist.trivial (G × H)).Fiber q.1) = trivialLift q.1 := fun _ h2 ↦
        Subtype.ext (Prod.ext (one_mul (1 : Circle)) h2)
      rw [hL_lift, LineFiber.coord_mk, sectionSlice_apply, fiberL2Slice_apply,
        LineFiber.fiberMul_mk, LineFiber.fiberCast_mk]
      have hR_lift : ∀ h1 h2,
          (⟨(Twist.trivial G).mul (trivialLift α.1).1 (trivialLift γ₂).1 h1, h2⟩ :
            (Twist.trivial G).Fiber γ'.1) = trivialLift γ'.1 := fun _ h2 ↦
        Subtype.ext (Prod.ext (one_mul (1 : Circle)) h2)
      rw [hR_lift, LineFiber.coord_mk, hcoord_ξ]
    have hcoord_sum : LineFiber.coord (trivialLift q.1) (fiberRepCLM F (x, y) ξ q) =
        ∑ η : SourceFiber H y, LineFiber.coord (trivialLift γ'.1)
          (fiberRepCLM (sectionSlice F (eH η).1) x (fiberL2Slice ξ η) γ') := by
      let φq := (LineFiber.equivOfLift (trivialLift q.1)).symm
      let φγ := (LineFiber.equivOfLift (trivialLift γ'.1)).symm
      change φq (fiberRepCLM F (x, y) ξ q) =
        ∑ η : SourceFiber H y, φγ (fiberRepCLM (sectionSlice F (eH η).1) x (fiberL2Slice ξ η) γ')
      rw [hrep_F, Finset.sum_product_right, map_sum φq]
      simp_rw [map_sum φq]
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [fiberRepCLM_apply, fiberRepFun_eq_sum_of_subset _ _ _ _ (F := FG)
          (Finset.subset_union_right.trans' (Finset.subset_biUnion_of_mem
            (fun η : SourceFiber H y ↦
              CompactlySupportedSection.rangeSupportFinset (sectionSlice F (eH η).1) γ'.1.right)
            (Finset.mem_univ η))),
        map_sum φγ]
      exact Finset.sum_congr rfl fun α _ ↦ hcoord_term α η
    have hinner_lhs : ⟪ζ q, fiberRepCLM F (x, y) ξ q⟫_ℂ =
        star (LineFiber.coord (trivialLift q.1) (ζ q)) *
          LineFiber.coord (trivialLift q.1) (fiberRepCLM F (x, y) ξ q) := by
      conv_lhs =>
        rw [← LineFiber.mk_coord (trivialLift q.1) (ζ q),
          ← LineFiber.mk_coord (trivialLift q.1) (fiberRepCLM F (x, y) ξ q), LineFiber.inner_mk]
    have hinner_rhs : ∀ η : SourceFiber H y,
        ⟪fiberL2Slice ζ η' γ',
          fiberRepCLM (sectionSlice F (eH η).1) x (fiberL2Slice ξ η) γ'⟫_ℂ =
          star (LineFiber.coord (trivialLift γ'.1) (fiberL2Slice ζ η' γ')) *
            LineFiber.coord (trivialLift γ'.1)
              (fiberRepCLM (sectionSlice F (eH η).1) x (fiberL2Slice ξ η) γ') := fun η ↦ by
      conv_lhs =>
        rw [← LineFiber.mk_coord (trivialLift γ'.1) (fiberL2Slice ζ η' γ'),
          ← LineFiber.mk_coord (trivialLift γ'.1)
            (fiberRepCLM (sectionSlice F (eH η).1) x (fiberL2Slice ξ η) γ'), LineFiber.inner_mk]
    have hζ_coord : LineFiber.coord (trivialLift q.1) (ζ q) =
        LineFiber.coord (trivialLift γ'.1) (fiberL2Slice ζ η' γ') := by
      rw [fiberL2Slice_apply, LineFiber.coord_mk]
    rw [hinner_lhs, hcoord_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [hζ_coord, ← hinner_rhs η]
    simp_rw [heH_apply η]
  have hterm_bound : ∀ η' η : SourceFiber H y,
      ‖⟪fiberL2Slice w η',
        fiberRepCLM (sectionSlice F (gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])))
          x (fiberL2Slice ξ η)⟫_ℂ‖ ≤
        c * F.schwartzNorm L_prod p * ‖fiberL2Slice w η'‖ * ‖fiberL2Slice ξ η‖ := fun η' η ↦ by
    let β₀ := gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])
    have hop : ‖fiberRepCLM (sectionSlice F β₀) x‖ ≤ c * F.schwartzNorm L_prod p := by
      calc ‖fiberRepCLM (sectionSlice F β₀) x‖
          = ‖fiberRepOfCStar (Twist.trivial G) x
              (toReducedGroupoidCStar (Twist.trivial G) (sectionSlice F β₀))‖ := by
            rw [fiberRepOfCStar_toReducedGroupoidCStar]
        _ ≤ (sectionSlice F β₀).reducedNorm := norm_fiberRepOfCStar_le x _
        _ ≤ c * (sectionSlice F β₀).schwartzNorm L p := hrd_G (sectionSlice F β₀)
        _ ≤ c * F.schwartzNorm L_prod p :=
            mul_le_mul_of_nonneg_left (sectionSlice_schwartzNorm_le F L p hLcont β₀) hc.le
    calc ‖⟪fiberL2Slice w η', fiberRepCLM (sectionSlice F β₀) x (fiberL2Slice ξ η)⟫_ℂ‖
        ≤ ‖fiberL2Slice w η'‖ * ‖fiberRepCLM (sectionSlice F β₀) x (fiberL2Slice ξ η)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖fiberL2Slice w η'‖ * (‖fiberRepCLM (sectionSlice F β₀) x‖ * ‖fiberL2Slice ξ η‖) :=
          mul_le_mul_of_nonneg_left ((fiberRepCLM _ x).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖fiberL2Slice w η'‖ * ((c * F.schwartzNorm L_prod p) * ‖fiberL2Slice ξ η‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) (norm_nonneg _)
      _ = c * F.schwartzNorm L_prod p * ‖fiberL2Slice w η'‖ * ‖fiberL2Slice ξ η‖ := by ring
  have hcs_sum : ∀ v : FiberL2 (Twist.trivial (G × H)) (x, y),
      ∑ η : SourceFiber H y, ‖fiberL2Slice v η‖ ≤ Real.sqrt (N_H : ℝ) * ‖v‖ := fun v ↦ by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : SourceFiber H y ↦ (1 : ℝ)) (fun η ↦ ‖fiberL2Slice v η‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sum_norm_sq_fiberL2Slice] at h1
    have h2 : (∑ η : SourceFiber H y, ‖fiberL2Slice v η‖) ^ 2 ≤ (N_H : ℝ) * ‖v‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _))
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    refine (Real.sqrt_le_sqrt h2).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  calc ‖⟪w, w⟫_ℂ‖
      = ‖∑ η' : SourceFiber H y, ∑ η : SourceFiber H y,
          ⟪fiberL2Slice w η',
            fiberRepCLM (sectionSlice F (gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])))
              x (fiberL2Slice ξ η)⟫_ℂ‖ := by rw [← hsplit w]
    _ ≤ ∑ η' : SourceFiber H y, ∑ η : SourceFiber H y,
          ‖⟪fiberL2Slice w η',
            fiberRepCLM (sectionSlice F (gmul η'.1 (ginv η.1) (by rw [ginv_right, η'.2, η.2])))
              x (fiberL2Slice ξ η)⟫_ℂ‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ η' : SourceFiber H y, ∑ η : SourceFiber H y,
          c * F.schwartzNorm L_prod p * ‖fiberL2Slice w η'‖ * ‖fiberL2Slice ξ η‖ :=
        Finset.sum_le_sum fun η' _ ↦ Finset.sum_le_sum fun η _ ↦ hterm_bound η' η
    _ = c * F.schwartzNorm L_prod p *
          (∑ η' : SourceFiber H y, ‖fiberL2Slice w η'‖) *
          (∑ η : SourceFiber H y, ‖fiberL2Slice ξ η‖) := by
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ c * F.schwartzNorm L_prod p * (Real.sqrt (N_H : ℝ) * ‖w‖) *
          (Real.sqrt (N_H : ℝ) * ‖ξ‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hcs_sum w)
          (mul_nonneg hc.le (F.schwartzNorm_nonneg L_prod p))) (hcs_sum ξ)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (mul_nonneg hc.le (F.schwartzNorm_nonneg L_prod p))
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)))
    _ = c * (Real.sqrt (N_H : ℝ) * Real.sqrt (N_H : ℝ)) *
          F.schwartzNorm L_prod p * ‖w‖ * ‖ξ‖ := by ring
    _ = (c * (N_H : ℝ) * F.schwartzNorm L_prod p) * ‖w‖ * ‖ξ‖ := by
        rw [Real.mul_self_sqrt (by positivity)]

end WeygandtProduct

end ProductAndTwistPermanence

end Papers.arxiv_2412_05410
