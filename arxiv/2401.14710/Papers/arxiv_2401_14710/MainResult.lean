module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Erez, Or Ordentlich, Shlomo Shamai,
   "Lower Bounds on Mutual Information for Linear Codes Transmitted over Binary Input Channels,
   and for Information Combining", arXiv:2401.14710 (v1), https://arxiv.org/abs/2401.14710.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2401_14710.Channels
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section II: Shifted Binary Linear Codes, Memoryless Channel Recursion, and Theorem 1

Formalizes Section II of Erez, Ordentlich, and Shamai (`arXiv:2401.14710v1`): shifted binary linear
code distributions (`shiftedLinearCodePMF`), their coordinate marginals and prefix fiber
conditioning structure, the memoryless mutual-information recursion (Eq. (11)–(18)), Theorem 1
(`bscMutualInfo_shiftedLinearCodePMF_ge`, `thm_main`), and Remark 1
(`remark1_capacity_fraction_ge`).
-/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
namespace Papers.arxiv_2401_14710
private lemma becChannel_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : becChannel t ht0 ht1 =
    erasureChannel (ZMod 2) (1 - t) (sub_nonneg.mpr ht1) (sub_le_self 1 ht0) := rfl
private lemma bscChannel_def (t : ℝ) : bscChannel t =
    bscCrossover (invBinEntropy2 (1 - t)) (invBinEntropy2_nonneg _) (invBinEntropy2_le_one _) := rfl
private lemma becMutualInfo_def (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : PMF (Fin n → ZMod 2)) :
    becMutualInfo n t ht0 ht1 p = channelMutualInfo p (dmcExtend n (becChannel t ht0 ht1)) := rfl
private lemma bscMutualInfo_def (n : ℕ) (t : ℝ) (p : PMF (Fin n → ZMod 2)) :
    bscMutualInfo n t p = channelMutualInfo p (dmcExtend n (bscChannel t)) := rfl
private lemma channelComp_def {X Y Z : Type*} (W₁ : DiscreteChannel X Z)
    (W₂ : DiscreteChannel Z Y) : channelComp W₁ W₂ = fun x ↦ (W₁ x).bind W₂ := rfl
private lemma channelComp_apply {X Y Z : Type*} (W₁ : DiscreteChannel X Z)
    (W₂ : DiscreteChannel Z Y) (x : X) : channelComp W₁ W₂ x = (W₁ x).bind W₂ := rfl
/-- Uniform distribution $X^n_{C, u} \sim \mathrm{Uniform}(C + u)$ on a shifted linear code. -/
def shiftedLinearCodePMF {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (u : Fin n → ZMod 2) : PMF (Fin n → ZMod 2) := by
  classical
  exact (PMF.uniformFintype C).map (fun c : C ↦ c.1 + u)
/-- Pointwise evaluation of `shiftedLinearCodePMF C u` at `x : Fin n → ZMod 2`. -/
theorem shiftedLinearCodePMF_apply {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    [inst : DecidablePred (· ∈ C)] (u x : Fin n → ZMod 2) :
    shiftedLinearCodePMF C u x = if x - u ∈ C then (Fintype.card C : ℝ≥0∞)⁻¹ else 0 := by
  rw [shiftedLinearCodePMF]; obtain rfl := Subsingleton.elim (Classical.decPred (· ∈ C)) inst
  rw [PMF.map_apply]; by_cases hx : x - u ∈ C
  · simp only [hx, ↓reduceIte]; rw [tsum_eq_single (⟨x - u, hx⟩ : C)]
    · simp [sub_add_cancel]
    · rintro ⟨c, hc⟩ hne
      simp [show x ≠ c + u from fun h ↦ hne (Subtype.ext (by dsimp; rw [h, add_sub_cancel_right]))]
  · simp only [hx, ↓reduceIte]; exact tsum_eq_zero_iff.mpr fun ⟨c, hc⟩ ↦ by
      simp [show x ≠ c + u from fun h ↦ hx (by rw [h, add_sub_cancel_right]; exact hc)]
private lemma pmf_eq_of_const_on {α : Type*} [Finite α] {q₁ q₂ : PMF α} (S : Set α)
    [DecidablePred (· ∈ S)] {a₁ a₂ : ℝ≥0∞} (hq₁ : ∀ x, q₁ x = if x ∈ S then a₁ else 0)
    (hq₂ : ∀ x, q₂ x = if x ∈ S then a₂ else 0) : q₁ = q₂ := by
  cases nonempty_fintype α
  have h1 : (∑ x : α, if x ∈ S then a₁ else 0) = 1 := by
    rw [← q₁.tsum_coe, tsum_fintype]; exact Finset.sum_congr rfl fun x _ ↦ (hq₁ x).symm
  have h2 : (∑ x : α, if x ∈ S then a₂ else 0) = 1 := by
    rw [← q₂.tsum_coe, tsum_fintype]; exact Finset.sum_congr rfl fun x _ ↦ (hq₂ x).symm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h1 h2
  have h0 : ((Finset.univ.filter (· ∈ S)).card : ℝ≥0∞) ≠ 0 := fun h ↦
    zero_ne_one ((zero_mul a₁).symm.trans (h ▸ h1))
  ext x; rw [hq₁, hq₂, (ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _)).mp (h1.trans h2.symm)]
private lemma map_linearMap_shiftedLinearCodePMF_apply {n : ℕ} {W : Type*} [DecidableEq W]
    [AddCommGroup W] [Module (ZMod 2) W] (C : LinearCode (ZMod 2) (Fin n)) (u : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) →ₗ[ZMod 2] W) [DecidablePred (· ∈ C)] [DecidablePred (· ∈ C.map f)]
    (y : W) : ((shiftedLinearCodePMF C u).map f) y =
      if y - f u ∈ C.map f then
        ∑ z : Fin n → ZMod 2, if f z = 0 ∧ z ∈ C then (Fintype.card C : ℝ≥0∞)⁻¹ else 0 else 0 := by
  rw [PMF.map_apply, tsum_fintype]; simp_rw [shiftedLinearCodePMF_apply]
  by_cases hy : y - f u ∈ C.map f
  · simp only [hy, ↓reduceIte]; rcases hy with ⟨c₀, hc₀, hfc₀⟩
    have hy_eq : y = f (c₀ + u) := by rw [map_add, hfc₀, sub_add_cancel]
    refine (Fintype.sum_equiv (Equiv.addRight (c₀ + u)) _ _ fun z ↦ ?_).symm
    have hmem : (z + (c₀ + u) - u ∈ C) ↔ z ∈ C := by
      rw [show z + (c₀ + u) - u = z + c₀ by abel, Submodule.add_mem_iff_left C hc₀]
    have hfy : (y = f (z + (c₀ + u))) ↔ f z = 0 := by
      rw [hy_eq, map_add (f := f) z (c₀ + u)]
      exact ⟨fun h ↦ add_right_cancel (h.symm.trans (zero_add _).symm), fun h ↦ by rw [h, zero_add]⟩
    simp only [Equiv.coe_addRight]
    by_cases hfz : f z = 0 <;> by_cases hz : z ∈ C <;>
      simp only [hfy, hmem, hfz, hz, ↓reduceIte, true_and, false_and, and_false]
  · simp only [hy, ↓reduceIte]; refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with h1 h2 <;> [exact False.elim (hy ⟨x - u, h2, by rw [map_sub, h1]⟩); rfl; rfl]
/-- Rank-$0$ base case $C = \perp$: $X^n_{\perp, u} = u$ deterministically (line 301). -/
@[simp] theorem shiftedLinearCodePMF_bot {n : ℕ} (u : Fin n → ZMod 2) :
    shiftedLinearCodePMF (⊥ : LinearCode (ZMod 2) (Fin n)) u = PMF.pure u := by
  classical
  exact pmf_eq_of_const_on ({u} : Set (Fin n → ZMod 2))
    (a₁ := (Fintype.card (⊥ : LinearCode (ZMod 2) (Fin n)) : ℝ≥0∞)⁻¹) (a₂ := 1)
    (fun x ↦ by rw [shiftedLinearCodePMF_apply]; simp [sub_eq_zero]) (fun x ↦ by simp)
theorem becMutualInfo_shiftedLinearCodePMF_bot (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u : Fin n → ZMod 2) : becMutualInfo n t ht0 ht1 (shiftedLinearCodePMF ⊥ u) = 0 := by
  simp [becMutualInfo_def]
theorem bscMutualInfo_shiftedLinearCodePMF_bot (n : ℕ) (t : ℝ) (u : Fin n → ZMod 2) :
    bscMutualInfo n t (shiftedLinearCodePMF ⊥ u) = 0 := by simp [bscMutualInfo_def]
/-- Non-degenerate coordinate marginal of $X^n_{C, u}$ is $\mathrm{Bern}(1/2)$ (line 303). -/
theorem map_coord_shiftedLinearCodePMF_of_exists_ne_zero {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (u : Fin n → ZMod 2) (i : Fin n) (hi : ∃ c ∈ C, c i ≠ 0) :
    (shiftedLinearCodePMF C u).map (fun x ↦ x i) = PMF.uniformFintype (ZMod 2) := by
  classical
  rcases hi with ⟨c, hcC, hci⟩
  have hci1 : c i = 1 := by
    generalize c i = x at hci ⊢; fin_cases x <;> [exact False.elim (hci rfl); rfl]
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  refine pmf_eq_of_const_on Set.univ
    (a₁ := ∑ z : Fin n → ZMod 2, if f z = 0 ∧ z ∈ C then (Fintype.card C : ℝ≥0∞)⁻¹ else 0)
    (a₂ := (Fintype.card (ZMod 2) : ℝ≥0∞)⁻¹) (fun y ↦ ?_)
    (fun y ↦ by simp [PMF.uniformFintype_apply])
  change ((shiftedLinearCodePMF C u).map f) y = _; rw [map_linearMap_shiftedLinearCodePMF_apply]
  have hmem : y - f u ∈ C.map f :=
    ⟨(y - u i) • c, Submodule.smul_mem C (y - u i) hcC, by simp [f, hci1]⟩
  simp [hmem]
/-- Degenerate coordinate marginal of $X^n_{C, u}$ when $\forall c \in C, c_i = 0$. -/
theorem map_coord_shiftedLinearCodePMF_of_forall_eq_zero {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (u : Fin n → ZMod 2) (i : Fin n) (hi : ∀ c ∈ C, c i = 0) :
    (shiftedLinearCodePMF C u).map (fun x ↦ x i) = PMF.pure (u i) := by
  classical
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj i
  refine pmf_eq_of_const_on {u i}
    (a₁ := ∑ z : Fin n → ZMod 2, if f z = 0 ∧ z ∈ C then (Fintype.card C : ℝ≥0∞)⁻¹ else 0)
    (a₂ := 1) (fun y ↦ ?_) (fun y ↦ by simp [PMF.pure_apply])
  change ((shiftedLinearCodePMF C u).map f) y = _; rw [map_linearMap_shiftedLinearCodePMF_apply]
  have hiff : (y - f u ∈ C.map f) ↔ y = u i :=
    ⟨fun ⟨c, hcC, hfc⟩ ↦ sub_eq_zero.mp (hfc.symm.trans (hi c hcC)),
      fun hy ↦ ⟨0, C.zero_mem, by simp [f, hy]⟩⟩
  simp [hiff]
@[simp] theorem pmfEntropyBase_two_uniformFintype_zmod2 :
    pmfEntropyBase 2 (PMF.uniformFintype (ZMod 2)) = 1 := by
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    show pmfShannonEntropyReal (PMF.uniformFintype (ZMod 2)) = Real.log 2 by
      simpa using (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (ZMod 2))).mpr rfl,
    div_self (Real.log_pos (by norm_num)).ne']
@[simp] theorem channelMutualInfo_uniformFintype_becChannel (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    channelMutualInfo (PMF.uniformFintype (ZMod 2)) (becChannel t ht0 ht1) = t := by
  rw [channelMutualInfo_becChannel, pmfEntropyBase_two_uniformFintype_zmod2, mul_one]
@[simp] theorem channelMutualInfo_uniformFintype_bscChannel {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    channelMutualInfo (PMF.uniformFintype (ZMod 2)) (bscChannel t) = t := by
  rw [channelMutualInfo_bscChannel _ ht0 ht1, show (PMF.uniformFintype (ZMod 2) 1).toReal = 1 / 2 by
      rw [PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, one_div], binConv_half_left, binEntropy2_half]; ring
/-- Single-coordinate BEC mutual information $I_{\mathrm{BEC}}^{(\eta_t)}(X_i; Y_i) = \eta_t$
when coordinate $i$ is non-degenerate in $C$ (Eq. (9)). -/
theorem channelMutualInfo_coord_shiftedLinearCodePMF_becChannel {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (u : Fin n → ZMod 2) (i : Fin n) (hi : ∃ c ∈ C, c i ≠ 0)
    (t : ℝ) : channelMutualInfo ((shiftedLinearCodePMF C u).map (fun x ↦ x i))
      (becChannel (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)) =
      bscSdpiCoeff t := by
  rw [map_coord_shiftedLinearCodePMF_of_exists_ne_zero C u i hi,
    channelMutualInfo_uniformFintype_becChannel]
/-- Single-coordinate BSC mutual information $I_{\mathrm{BSC}}^{(t)}(X_i; Y_i) = t$ when
coordinate $i$ is non-degenerate in $C$ (Eq. (9)). -/
theorem channelMutualInfo_coord_shiftedLinearCodePMF_bscChannel {n : ℕ}
    (C : LinearCode (ZMod 2) (Fin n)) (u : Fin n → ZMod 2) (i : Fin n) (hi : ∃ c ∈ C, c i ≠ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    channelMutualInfo ((shiftedLinearCodePMF C u).map (fun x ↦ x i)) (bscChannel t) = t := by
  rw [map_coord_shiftedLinearCodePMF_of_exists_ne_zero C u i hi,
    channelMutualInfo_uniformFintype_bscChannel ht0 ht1]
/-- Single-coordinate inequality $I_{\mathrm{BSC}}^{(t)}(X_i; Y_i) \ge \alpha_t
I_{\mathrm{BEC}}^{(\eta_t)}(X_i; Y_i)$ for every coordinate $i$ and $t \in [0, 1]$. -/
theorem channelMutualInfo_coord_shiftedLinearCodePMF_ge {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (u : Fin n → ZMod 2) (i : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bscCapSdpiRatio t * channelMutualInfo ((shiftedLinearCodePMF C u).map (fun x ↦ x i))
        (becChannel (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)) ≤
      channelMutualInfo ((shiftedLinearCodePMF C u).map (fun x ↦ x i)) (bscChannel t) := by
  by_cases hi : ∃ c ∈ C, c i ≠ 0
  · rw [channelMutualInfo_coord_shiftedLinearCodePMF_becChannel C u i hi t,
      channelMutualInfo_coord_shiftedLinearCodePMF_bscChannel C u i hi ht0 ht1, bscCapSdpiRatio_def]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · rw [div_mul_cancel₀ _ (bscSdpiCoeff_pos ht_pos ht1).ne']
  · push Not at hi; rw [map_coord_shiftedLinearCodePMF_of_forall_eq_zero C u i hi,
      channelMutualInfo_pure, channelMutualInfo_pure, mul_zero]
/-- Linear projection onto the first $n$ coordinates of $\{0, 1\}^{n+1}$ (`Fin.init`). -/
def initLinearMap (n : ℕ) : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
  ⟨⟨Fin.init, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Linear projection onto the last coordinate of $\{0, 1\}^{n+1}$ (`Fin.last n`). -/
def lastLinearMap (n : ℕ) : (Fin (n + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj (Fin.last n)
/-- Prefix marginal `Fin.init` of $X^{n+1}_{C, u}$ is uniform on `C.map (initLinearMap n) + u^n`. -/
theorem map_init_shiftedLinearCodePMF {n : ℕ} (C : LinearCode (ZMod 2) (Fin (n + 1)))
    (u : Fin (n + 1) → ZMod 2) : (shiftedLinearCodePMF C u).map Fin.init =
      shiftedLinearCodePMF (C.map (initLinearMap n)) (Fin.init u) := by
  classical
  change (shiftedLinearCodePMF C u).map (initLinearMap n) =
    shiftedLinearCodePMF (C.map (initLinearMap n)) (initLinearMap n u)
  exact pmf_eq_of_const_on ({y : Fin n → ZMod 2 | y - initLinearMap n u ∈ C.map (initLinearMap n)})
    (fun y ↦ map_linearMap_shiftedLinearCodePMF_apply C u (initLinearMap n) y)
    (fun y ↦ shiftedLinearCodePMF_apply (C.map (initLinearMap n)) (initLinearMap n u) y)
/-- Existence of $c_0 \in C$ with $(c_0 + u)_{n+1} = b$ when $b$ has nonzero marginal mass. -/
theorem exists_codeword_last_eq_of_map_ne_zero {n : ℕ} (C : LinearCode (ZMod 2) (Fin (n + 1)))
    (u : Fin (n + 1) → ZMod 2) (b : ZMod 2)
    (hb : (shiftedLinearCodePMF C u).map (fun x ↦ x (Fin.last n)) b ≠ 0) :
    ∃ c₀ ∈ C, c₀ (Fin.last n) + u (Fin.last n) = b := by
  classical
  obtain ⟨x, hx_supp, rfl⟩ := (PMF.mem_support_map_iff (fun x : Fin (n + 1) → ZMod 2 ↦
    x (Fin.last n)) (shiftedLinearCodePMF C u) b).mp
    (((shiftedLinearCodePMF C u).map (fun x ↦ x (Fin.last n))).mem_support_iff b |>.mpr hb)
  have hx_ne := (shiftedLinearCodePMF C u).mem_support_iff x |>.mp hx_supp
  rw [shiftedLinearCodePMF_apply] at hx_ne
  by_cases hxC : x - u ∈ C <;> [exact ⟨x - u, hxC, by simp⟩; simp [hxC] at hx_ne]
/-- Fiber conditioning of $X^{n+1}_{C, u}$ on $X_{n+1} = b$ yields a shifted linear code PMF. -/
theorem fiberCond_last_shiftedLinearCodePMF {n : ℕ} (C : LinearCode (ZMod 2) (Fin (n + 1)))
    (u : Fin (n + 1) → ZMod 2) (b : ZMod 2)
    (hb : (shiftedLinearCodePMF C u).map (fun x ↦ x (Fin.last n)) b ≠ 0)
    {c₀ : Fin (n + 1) → ZMod 2} (hc₀ : c₀ ∈ C) (hcb : c₀ (Fin.last n) + u (Fin.last n) = b) :
    (shiftedLinearCodePMF C u).fiberCond (fun x ↦ x (Fin.last n)) b hb =
      shiftedLinearCodePMF (C ⊓ LinearMap.ker (lastLinearMap n)) (c₀ + u) := by
  classical
  let K : LinearCode (ZMod 2) (Fin (n + 1)) := C ⊓ LinearMap.ker (lastLinearMap n)
  refine pmf_eq_of_const_on ({x : Fin (n + 1) → ZMod 2 | x - (c₀ + u) ∈ K})
    (a₁ := (Fintype.card C : ℝ≥0∞)⁻¹ *
      ((shiftedLinearCodePMF C u).map (fun x ↦ x (Fin.last n)) b)⁻¹)
    (a₂ := (Fintype.card K : ℝ≥0∞)⁻¹)
    (fun x ↦ ?_) (fun x ↦ shiftedLinearCodePMF_apply K (c₀ + u) x)
  rw [PMF.fiberCond_apply]
  have hmem : (x - (c₀ + u) ∈ K) ↔ (x (Fin.last n) = b ∧ x - u ∈ C) := by
    rw [Submodule.mem_inf, LinearMap.mem_ker, show (x - (c₀ + u) ∈ C) ↔ x - u ∈ C by
        rw [show x - (c₀ + u) = (x - u) - c₀ by abel, Submodule.sub_mem_iff_left C hc₀],
      show lastLinearMap n (x - (c₀ + u)) = 0 ↔ x (Fin.last n) = b by
        change x (Fin.last n) - (c₀ (Fin.last n) + u (Fin.last n)) = 0 ↔ x (Fin.last n) = b
        rw [hcb, sub_eq_zero], and_comm]
  dsimp [Set.indicator]; rw [shiftedLinearCodePMF_apply]
  by_cases h1 : x (Fin.last n) = b <;> by_cases h2 : x - u ∈ C <;> simp [hmem, h1, h2]
/-- Conditional prefix distribution of `Fin.init` given $X_{n+1} = b$ is a shifted linear code. -/
theorem map_init_fiberCond_last_shiftedLinearCodePMF {n : ℕ} (C : LinearCode (ZMod 2) (Fin (n + 1)))
    (u : Fin (n + 1) → ZMod 2) (b : ZMod 2)
    (hb : (shiftedLinearCodePMF C u).map (fun x ↦ x (Fin.last n)) b ≠ 0)
    {c₀ : Fin (n + 1) → ZMod 2} (hc₀ : c₀ ∈ C) (hcb : c₀ (Fin.last n) + u (Fin.last n) = b) :
    ((shiftedLinearCodePMF C u).fiberCond (fun x ↦ x (Fin.last n)) b hb).map Fin.init =
      shiftedLinearCodePMF
        ((C ⊓ LinearMap.ker (lastLinearMap n)).map (initLinearMap n)) (Fin.init (c₀ + u)) := by
  rw [fiberCond_last_shiftedLinearCodePMF C u b hb hc₀ hcb, map_init_shiftedLinearCodePMF]
/-- Product of two discrete channels $W_1$ and $W_2$ on $X_1 \times X_2$. -/
def prodChannel {X₁ X₂ Y₁ Y₂ : Type*} (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) : DiscreteChannel (X₁ × X₂) (Y₁ × Y₂) :=
  fun x ↦ (W₁ x.1).bind fun y₁ ↦ (W₂ x.2).map fun y₂ ↦ (y₁, y₂)
@[simp] theorem prodChannel_apply {X₁ X₂ Y₁ Y₂ : Type*} (W₁ : DiscreteChannel X₁ Y₁)
    (W₂ : DiscreteChannel X₂ Y₂) (x : X₁ × X₂) (y : Y₁ × Y₂) :
    prodChannel W₁ W₂ x y = W₁ x.1 y.1 * W₂ x.2 y.2 := by
  classical
  rw [prodChannel, PMF.bind_apply, tsum_eq_single y.1]
  · rw [PMF.map_apply, tsum_eq_single y.2]
    · simp
    · intro y₂' hy₂'; simp [show y ≠ (y.1, y₂') from fun h ↦ hy₂' (Prod.ext_iff.mp h).2.symm]
  · intro y₁' hy₁'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y₂' ↦ by
      simp [show y ≠ (y₁', y₂') from fun h ↦ hy₁' (Prod.ext_iff.mp h).1.symm], mul_zero]
theorem pmfShannonEntropyReal_prodChannel_apply {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁] [Fintype Y₂]
    (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) (x : X₁ × X₂) :
    pmfShannonEntropyReal (prodChannel W₁ W₂ x) =
      pmfShannonEntropyReal (W₁ x.1) + pmfShannonEntropyReal (W₂ x.2) := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hterm : ∀ (y₁ : Y₁) (y₂ : Y₂), Real.negMulLog (prodChannel W₁ W₂ x (y₁, y₂)).toReal =
      (W₂ x.2 y₂).toReal * Real.negMulLog (W₁ x.1 y₁).toReal +
        (W₁ x.1 y₁).toReal * Real.negMulLog (W₂ x.2 y₂).toReal := fun y₁ y₂ ↦ by
    rw [prodChannel_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W₂ x.2).sum_toReal_eq_one, one_mul,
    ← Finset.mul_sum, ← pmfShannonEntropyReal_def, ← Finset.sum_mul, (W₁ x.1).sum_toReal_eq_one,
    one_mul]
/-- Invariance of `channelMutualInfo` under bijections on the input and output alphabets. -/
theorem channelMutualInfo_equiv {X X' Y Y' : Type*} [Fintype X] [Fintype X'] [Fintype Y]
    [Fintype Y'] (eX : X ≃ X') (eY : Y ≃ Y') (p : PMF X) (W : DiscreteChannel X Y) :
    channelMutualInfo (p.map eX) (fun x' ↦ (W (eX.symm x')).map eY) = channelMutualInfo p W := by
  have hout : channelOutputPMF (p.map eX) (fun x' ↦ (W (eX.symm x')).map eY) =
      (channelOutputPMF p W).map eY := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.bind_map, PMF.map_bind]
    congr 1; funext x; simp
  rw [channelMutualInfo_def, channelMutualInfo_def, hout,
    pmfShannonEntropyReal_map_of_injective _ eY.injective]
  congr 2; rw [← eX.sum_comp]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmap : (p.map eX) (eX x) = p x := by
    rw [PMF.map_apply, tsum_eq_single x] <;> [simp; (intro x' hx'; simp [eX.injective.ne hx'.symm])]
  rw [hmap, eX.symm_apply_apply, pmfShannonEntropyReal_map_of_injective _ eY.injective]
private lemma toReal_map_snd_apply {X₁ X₂ : Type*} [Fintype X₁] [Finite X₂] (p : PMF (X₁ × X₂))
    (x₂ : X₂) : (p.map Prod.snd x₂).toReal = ∑ x₁ : X₁, (p (x₁, x₂)).toReal := by
  classical
  cases nonempty_fintype X₂
  have h1 : p.map Prod.snd x₂ = ∑ x₁ : X₁, p (x₁, x₂) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type_right, Finset.sum_eq_single x₂]
    · simp
    · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun x₁ _ ↦ by simp [hx₂'.symm]
    · intro h; exact False.elim (h (Finset.mem_univ x₂))
  rw [h1, ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
private lemma toReal_map_fst_apply {X₁ X₂ : Type*} [Finite X₁] [Fintype X₂] (p : PMF (X₁ × X₂))
    (x₁ : X₁) : (p.map Prod.fst x₁).toReal = ∑ x₂ : X₂, (p (x₁, x₂)).toReal := by
  classical
  cases nonempty_fintype X₁
  have h1 : p.map Prod.fst x₁ = ∑ x₂ : X₂, p (x₁, x₂) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x₁]
    · simp
    · intro x₁' _ hx₁'; exact Finset.sum_eq_zero fun x₂ _ ↦ by simp [hx₁'.symm]
    · intro h; exact False.elim (h (Finset.mem_univ x₁))
  rw [h1, ENNReal.toReal_sum fun _ _ ↦ p.apply_ne_top _]
private lemma map_fst_fiberCond_snd {X₁ X₂ : Type*} (q : PMF (X₁ × X₂)) (x₁ : X₁) (x₂ : X₂)
    (hx₂ : q.map Prod.snd x₂ ≠ 0) :
    (q.fiberCond Prod.snd x₂ hx₂).map Prod.fst x₁ = q (x₁, x₂) * (q.map Prod.snd x₂)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_eq_single (x₁, x₂)]
  · simp [PMF.fiberCond_apply]
  · rintro ⟨x₁', x₂'⟩ hne; by_cases hx : x₂' = x₂
    · subst hx; simp [show x₁ ≠ x₁' from fun h ↦ hne (Prod.ext h.symm rfl)]
    · simp [PMF.fiberCond_apply, Set.indicator, hx]
/-- Joint distribution of $(Y_1, X_2)$ induced by $p : \mathrm{PMF}(X_1 \times X_2)$ and $W_1$. -/
def fstOutputSndInputPMF {X₁ X₂ Y₁ : Type*} (p : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) : PMF (Y₁ × X₂) :=
  p.bind fun x ↦ (W₁ x.1).map fun y₁ ↦ (y₁, x.2)
theorem fstOutputSndInputPMF_apply {X₁ X₂ Y₁ : Type*} [Fintype X₁] [Finite X₂]
    (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) (y₁ : Y₁) (x₂ : X₂) :
    fstOutputSndInputPMF p W₁ (y₁, x₂) = ∑ x₁ : X₁, p (x₁, x₂) * W₁ x₁ y₁ := by
  classical
  cases nonempty_fintype X₂
  rw [fstOutputSndInputPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type_right,
    Finset.sum_eq_single x₂]
  · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [PMF.map_apply, tsum_eq_single y₁] <;> [simp; (intro y₁' hy₁'; simp [hy₁'.symm])]
  · intro x₂' _ hx₂'; exact Finset.sum_eq_zero fun x₁ _ ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y₁' ↦ by simp [hx₂'.symm], mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ x₂))
@[simp] theorem map_fst_fstOutputSndInputPMF {X₁ X₂ Y₁ : Type*} (p : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) :
    (fstOutputSndInputPMF p W₁).map Prod.fst = channelOutputPMF (p.map Prod.fst) W₁ := by
  rw [fstOutputSndInputPMF, PMF.map_bind, channelOutputPMF_def, PMF.bind_map]; congr 1; funext x
  rw [PMF.map_comp, show Prod.fst ∘ (fun y₁ : Y₁ ↦ (y₁, x.2)) = id from rfl, PMF.map_id]; rfl
@[simp] theorem map_snd_fstOutputSndInputPMF {X₁ X₂ Y₁ : Type*} (p : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) : (fstOutputSndInputPMF p W₁).map Prod.snd = p.map Prod.snd := by
  rw [fstOutputSndInputPMF, PMF.map_bind, ← PMF.bind_pure_comp]; congr 1; funext x
  rw [PMF.map_comp, show Prod.snd ∘ (fun y₁ : Y₁ ↦ (y₁, x.2)) = Function.const Y₁ x.2 from rfl,
    PMF.map_const]; rfl
/-- Posterior conditional distribution $P_{X_2 \mid Y_1}$ of $X_2$ given $Y_1 = y_1$. -/
def posteriorSndChannel {X₁ X₂ Y₁ : Type*} (p : PMF (X₁ × X₂))
    (W₁ : DiscreteChannel X₁ Y₁) : DiscreteChannel Y₁ X₂ :=
  let qJoint := fstOutputSndInputPMF p W₁
  fun y₁ ↦ if hy₁ : qJoint.map Prod.fst y₁ ≠ 0 then (qJoint.fiberCond Prod.fst y₁ hy₁).map Prod.snd
    else p.map Prod.snd
@[simp] theorem channelJointPMF_posteriorSndChannel {X₁ X₂ Y₁ : Type*}
    (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) :
    channelJointPMF (channelOutputPMF (p.map Prod.fst) W₁) (posteriorSndChannel p W₁) =
      fstOutputSndInputPMF p W₁ := by
  classical
  let qJoint := fstOutputSndInputPMF p W₁
  ext ⟨y₁, x₂⟩; rw [channelJointPMF_apply, ← map_fst_fstOutputSndInputPMF p W₁]
  change qJoint.map Prod.fst y₁ * posteriorSndChannel p W₁ y₁ x₂ = qJoint (y₁, x₂)
  dsimp [posteriorSndChannel]; by_cases hy₁ : qJoint.map Prod.fst y₁ = 0
  · rw [dite_eq_right (not_not.mpr hy₁), hy₁, zero_mul]; symm; by_contra hne
    exact (((qJoint.map Prod.fst).mem_support_iff y₁).mp
      ((PMF.mem_support_map_iff Prod.fst qJoint y₁).mpr
        ⟨(y₁, x₂), (qJoint.mem_support_iff _).mpr hne, rfl⟩)) hy₁
  · have hcond : (qJoint.fiberCond Prod.fst y₁ hy₁).map Prod.snd x₂ =
        qJoint (y₁, x₂) * (qJoint.map Prod.fst y₁)⁻¹ := by
      rw [PMF.map_apply, tsum_eq_single (y₁, x₂)]
      · simp [PMF.fiberCond_apply]
      · rintro ⟨y₁', x₂'⟩ hne; by_cases hy : y₁' = y₁
        · subst hy; simp [show x₂ ≠ x₂' from fun h ↦ hne (Prod.ext rfl h.symm)]
        · simp [PMF.fiberCond_apply, Set.indicator, hy]
    rw [dite_eq_left hy₁, hcond, mul_comm (qJoint _), ← mul_assoc,
      ENNReal.mul_inv_cancel hy₁ ((qJoint.map Prod.fst).apply_ne_top y₁), one_mul]
@[simp] theorem channelOutputPMF_posteriorSndChannel {X₁ X₂ Y₁ : Type*}
    (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) :
    channelOutputPMF (channelOutputPMF (p.map Prod.fst) W₁) (posteriorSndChannel p W₁) =
      p.map Prod.snd := by
  rw [← map_snd_channelJointPMF, channelJointPMF_posteriorSndChannel, map_snd_fstOutputSndInputPMF]
@[simp] theorem channelJointPMF_channelComp_posteriorSndChannel {X₁ X₂ Y₁ Y₂ : Type*}
    (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelJointPMF (channelOutputPMF (p.map Prod.fst) W₁)
        (channelComp (posteriorSndChannel p W₁) W₂) =
      channelOutputPMF p (prodChannel W₁ W₂) := by
  have hbind : ∀ (q : PMF Y₁) (K : DiscreteChannel Y₁ X₂), channelJointPMF q (channelComp K W₂) =
      (channelJointPMF q K).bind (fun z ↦ (W₂ z.2).map (fun y₂ ↦ (z.1, y₂))) := fun q K ↦ by
    rw [channelJointPMF_def, channelJointPMF_def, PMF.bind_bind]
    congr 1; funext y₁; rw [PMF.bind_map, channelComp_apply, PMF.map_bind]; rfl
  rw [hbind, channelJointPMF_posteriorSndChannel, fstOutputSndInputPMF, PMF.bind_bind,
    channelOutputPMF_def]; congr 1; funext x; rw [PMF.bind_map, prodChannel]; rfl
theorem channelOutputPMF_channelComp_posteriorSndChannel {X₁ X₂ Y₁ Y₂ : Type*}
    (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelOutputPMF (channelOutputPMF (p.map Prod.fst) W₁)
        (channelComp (posteriorSndChannel p W₁) W₂) = channelOutputPMF (p.map Prod.snd) W₂ := by
  rw [channelOutputPMF_channelComp, channelOutputPMF_posteriorSndChannel]
/-- Memoryless product channel mutual information identity (general form of Eq. (11)). -/
theorem channelMutualInfo_prodChannel {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    [Fintype Y₂] (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) (W₂ : DiscreteChannel X₂ Y₂) :
    channelMutualInfo p (prodChannel W₁ W₂) =
      channelMutualInfo (p.map Prod.fst) W₁ + channelMutualInfo (p.map Prod.snd) W₂ -
        channelMutualInfo (channelOutputPMF (p.map Prod.fst) W₁)
          (channelComp (posteriorSndChannel p W₁) W₂) := by
  have hcond : (∑ x : X₁ × X₂, (p x).toReal * pmfShannonEntropyReal (prodChannel W₁ W₂ x)) =
      (∑ x₁ : X₁, ((p.map Prod.fst) x₁).toReal * pmfShannonEntropyReal (W₁ x₁)) +
        ∑ x₂ : X₂, ((p.map Prod.snd) x₂).toReal * pmfShannonEntropyReal (W₂ x₂) := by
    simp_rw [pmfShannonEntropyReal_prodChannel_apply, mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      change (∑ x₂ : X₂, (p (x₁, x₂)).toReal * pmfShannonEntropyReal (W₁ x₁)) = _
      rw [← Finset.sum_mul, ← toReal_map_fst_apply]
    · rw [Fintype.sum_prod_type_right]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      change (∑ x₁ : X₁, (p (x₁, x₂)).toReal * pmfShannonEntropyReal (W₂ x₂)) = _
      rw [← Finset.sum_mul, ← toReal_map_snd_apply]
  simp only [channelMutualInfo_def]; rw [← channelJointPMF_channelComp_posteriorSndChannel p W₁ W₂,
    pmfShannonEntropyReal_channelJointPMF, hcond,
    channelOutputPMF_channelComp_posteriorSndChannel]; ring
/-- Conditional distribution of $X_1$ given $X_2 = x_2$. -/
def condFstPMF {X₁ X₂ : Type*} (p : PMF (X₁ × X₂)) (x₂ : X₂) : PMF X₁ :=
  if hx₂ : p.map Prod.snd x₂ ≠ 0 then (p.fiberCond Prod.snd x₂ hx₂).map Prod.fst else p.map Prod.fst
private lemma map_snd_mul_condFstPMF_toReal {X₁ X₂ : Type*} [Finite X₁] [Finite X₂]
    (p : PMF (X₁ × X₂)) (x₁ : X₁) (x₂ : X₂) :
    (p.map Prod.snd x₂).toReal * (condFstPMF p x₂ x₁).toReal = (p (x₁, x₂)).toReal := by
  classical
  cases nonempty_fintype X₁; cases nonempty_fintype X₂; dsimp [condFstPMF]
  by_cases hx₂ : p.map Prod.snd x₂ = 0
  · rw [dite_eq_right (not_not.mpr hx₂), hx₂, ENNReal.toReal_zero, zero_mul]
    have h0 := toReal_map_snd_apply p x₂; rw [hx₂, ENNReal.toReal_zero] at h0
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
      h0.symm x₁ (Finset.mem_univ x₁)).symm
  · rw [dite_eq_left hx₂, map_fst_fiberCond_snd, ← ENNReal.toReal_mul, mul_comm (p.map Prod.snd x₂),
      mul_assoc, ENNReal.inv_mul_cancel hx₂ ((p.map Prod.snd).apply_ne_top x₂), mul_one]
/-- Markov chain mutual information difference identity (general form of Eq. (16)). -/
theorem channelMutualInfo_posteriorSndChannel {X₁ X₂ Y₁ : Type*} [Fintype X₁] [Fintype X₂]
    [Fintype Y₁] (p : PMF (X₁ × X₂)) (W₁ : DiscreteChannel X₁ Y₁) :
    channelMutualInfo (channelOutputPMF (p.map Prod.fst) W₁) (posteriorSndChannel p W₁) =
      channelMutualInfo (p.map Prod.fst) W₁ -
        ∑ x₂ : X₂, (p.map Prod.snd x₂).toReal * channelMutualInfo (condFstPMF p x₂) W₁ := by
  let qJ := fstOutputSndInputPMF p W₁
  have hq_ent := (congrArg pmfShannonEntropyReal
    (channelJointPMF_posteriorSndChannel p W₁)).symm.trans (pmfShannonEntropyReal_channelJointPMF
      (channelOutputPMF (p.map Prod.fst) W₁) (posteriorSndChannel p W₁))
  have hgroup := pmfShannonEntropyReal_grouping qJ Prod.snd
  have hfiber_ent : ∀ (x₂ : X₂) (hx₂ : qJ.map Prod.snd x₂ ≠ 0),
      pmfShannonEntropyReal (qJ.fiberCond Prod.snd x₂ hx₂) =
        pmfShannonEntropyReal (channelOutputPMF (condFstPMF p x₂) W₁) := fun x₂ hx₂ ↦ by
    have hinj : Set.InjOn Prod.fst (qJ.fiberCond Prod.snd x₂ hx₂).support := by
      rintro ⟨y₁, z₁⟩ hz₁ ⟨y₂, z₂⟩ hz₂ (rfl : y₁ = y₂)
      rw [PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
        at hz₁ hz₂
      exact Prod.ext rfl (hz₁.1.trans hz₂.1.symm)
    rw [← (pmfShannonEntropyReal_map_eq_iff _ Prod.fst).mpr hinj]; congr 1; ext y₁
    apply (ENNReal.toReal_eq_toReal_iff' (((qJ.fiberCond Prod.snd x₂ hx₂).map Prod.fst).apply_ne_top
      y₁) ((channelOutputPMF (condFstPMF p x₂) W₁).apply_ne_top y₁)).mp
    have hx₂' : p.map Prod.snd x₂ ≠ 0 := by rwa [← map_snd_fstOutputSndInputPMF p W₁]
    apply mul_left_cancel₀ (ENNReal.toReal_pos hx₂' ((p.map Prod.snd).apply_ne_top x₂)).ne'
    rw [map_fst_fiberCond_snd, map_snd_fstOutputSndInputPMF, ← ENNReal.toReal_mul,
      mul_comm (p.map Prod.snd x₂), mul_assoc,
      ENNReal.inv_mul_cancel hx₂' ((p.map Prod.snd).apply_ne_top x₂), mul_one,
      toReal_channelOutputPMF_apply, Finset.mul_sum]
    simp_rw [← mul_assoc, map_snd_mul_condFstPMF_toReal]; rw [fstOutputSndInputPMF_apply,
      ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (p.apply_ne_top _) ((W₁ _).apply_ne_top _)]
    exact Finset.sum_congr rfl fun x₁ _ ↦ ENNReal.toReal_mul
  have hgroup' : pmfShannonEntropyReal qJ = pmfShannonEntropyReal (p.map Prod.snd) +
      ∑ x₂ : X₂, (p.map Prod.snd x₂).toReal *
        pmfShannonEntropyReal (channelOutputPMF (condFstPMF p x₂) W₁) := by
    rw [hgroup]; congr 1; · rw [map_snd_fstOutputSndInputPMF]
    · refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      by_cases hx₂ : qJ.map Prod.snd x₂ = 0
      · rw [dite_eq_right (not_not.mpr hx₂)]; rw [map_snd_fstOutputSndInputPMF] at hx₂; simp [hx₂]
      · rw [dite_eq_left hx₂, hfiber_ent x₂ hx₂, map_snd_fstOutputSndInputPMF]
  have hcond_cancel : (∑ x₂ : X₂, (p.map Prod.snd x₂).toReal *
        ∑ x₁ : X₁, (condFstPMF p x₂ x₁).toReal * pmfShannonEntropyReal (W₁ x₁)) =
      ∑ x₁ : X₁, (p.map Prod.fst x₁).toReal * pmfShannonEntropyReal (W₁ x₁) := by
    simp_rw [Finset.mul_sum, ← mul_assoc, map_snd_mul_condFstPMF_toReal]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← Finset.sum_mul, toReal_map_fst_apply]
  simp only [channelMutualInfo_def, channelOutputPMF_posteriorSndChannel]
  have hsum_div : (∑ x₂ : X₂, (p.map Prod.snd x₂).toReal *
        ((pmfShannonEntropyReal (channelOutputPMF (condFstPMF p x₂) W₁) -
          ∑ x₁ : X₁, (condFstPMF p x₂ x₁).toReal * pmfShannonEntropyReal (W₁ x₁)) / Real.log 2)) =
      ((∑ x₂ : X₂, (p.map Prod.snd x₂).toReal *
          pmfShannonEntropyReal (channelOutputPMF (condFstPMF p x₂) W₁)) -
        ∑ x₁ : X₁, (p.map Prod.fst x₁).toReal * pmfShannonEntropyReal (W₁ x₁)) / Real.log 2 := by
    rw [← hcond_cancel, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
  rw [hsum_div, ← sub_div]; congr 1; dsimp [qJ] at hgroup'; linarith [hq_ent, hgroup']
/-- Equivalence splitting `Fin (n + 1) → α` into `(Fin.init x, x (Fin.last n))`. -/
def initLastEquiv (n : ℕ) (α : Type*) : (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by ext <;> simp [Fin.init_snoc, Fin.snoc_last]

theorem dmcExtend_succ_eq_map_prodChannel {X Y : Type*} (n : ℕ)
    (W : DiscreteChannel X Y) (x : Fin (n + 1) → X) : dmcExtend (n + 1) W x =
      (prodChannel (dmcExtend n W) W (initLastEquiv n X x)).map (initLastEquiv n Y).symm := by
  classical
  ext y; rw [PMF.map_apply, tsum_eq_single (initLastEquiv n Y y)]
  · simp [prodChannel_apply, initLastEquiv, dmcExtend_apply, PMF.pi_apply, Fin.prod_univ_castSucc]
    rfl
  · intro z hz
    simp [show y ≠ (initLastEquiv n Y).symm z from fun h ↦ hz (by rw [h, Equiv.apply_symm_apply])]
theorem channelMutualInfo_dmcExtend_succ_eq_prodChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF (Fin (n + 1) → X)) (W : DiscreteChannel X Y) :
    channelMutualInfo p (dmcExtend (n + 1) W) =
      channelMutualInfo (p.map (initLastEquiv n X)) (prodChannel (dmcExtend n W) W) := by
  rw [← channelMutualInfo_equiv (initLastEquiv n X) (initLastEquiv n Y) p (dmcExtend (n + 1) W)]
  congr 1; funext x'; rw [dmcExtend_succ_eq_map_prodChannel, Equiv.apply_symm_apply, PMF.map_comp,
    Equiv.self_comp_symm, PMF.map_id]
/-- Conditional distribution of $X_{n+1}$ given the first $n$ outputs $Y^n = y^n$. -/
def posteriorLastInputChannel {X Y : Type*} (n : ℕ) (p : PMF (Fin (n + 1) → X))
    (W : DiscreteChannel X Y) : DiscreteChannel (Fin n → Y) X :=
  posteriorSndChannel (p.map (initLastEquiv n X)) (dmcExtend n W)
/-- Conditional distribution of `Fin.init x` given `x (Fin.last n) = b`. -/
def condInitPMF {X : Type*} {n : ℕ} (p : PMF (Fin (n + 1) → X)) (b : X) : PMF (Fin n → X) :=
  condFstPMF (p.map (initLastEquiv n X)) b
@[simp] theorem map_fst_map_initLastEquiv {X : Type*} {n : ℕ} (p : PMF (Fin (n + 1) → X)) :
    (p.map (initLastEquiv n X)).map Prod.fst = p.map Fin.init := by rw [PMF.map_comp]; congr 1
@[simp] theorem map_snd_map_initLastEquiv {X : Type*} {n : ℕ} (p : PMF (Fin (n + 1) → X)) :
    (p.map (initLastEquiv n X)).map Prod.snd = p.map (fun x ↦ x (Fin.last n)) := by
  rw [PMF.map_comp]; congr 1
private lemma map_equiv_fiberCond {α α' β : Type*} (e : α ≃ α') (p : PMF α) (f : α' → β) (b : β)
    (h1 : (p.map e).map f b ≠ 0) (h2 : p.map (f ∘ e) b ≠ 0) :
    (p.map e).fiberCond f b h1 = (p.fiberCond (f ∘ e) b h2).map e := by
  classical
  ext a'; symm; rw [PMF.map_apply, tsum_eq_single (e.symm a')]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.fiberCond_apply, PMF.map_comp]; congr 1
    have hmap : (p.map e) a' = p (e.symm a') := by
      rw [PMF.map_apply, tsum_eq_single (e.symm a')]
      · simp
      · intro a ha; simp [show a' ≠ e a from fun h ↦ ha (by rw [h, Equiv.symm_apply_apply])]
    by_cases hfa : f a' = b <;> simp [Set.indicator, Function.comp_apply, hfa, hmap]
  · intro a ha; simp [show a' ≠ e a from fun h ↦ ha (by rw [h, Equiv.symm_apply_apply])]
theorem condInitPMF_eq_ite {X : Type*} {n : ℕ} (p : PMF (Fin (n + 1) → X)) (b : X) :
    condInitPMF p b = if hb : p.map (fun x ↦ x (Fin.last n)) b ≠ 0 then
        (p.fiberCond (fun x ↦ x (Fin.last n)) b hb).map Fin.init else p.map Fin.init := by
  dsimp [condInitPMF, condFstPMF]; have hsnd := map_snd_map_initLastEquiv p
  by_cases hb : p.map (fun x ↦ x (Fin.last n)) b = 0
  · have hb' : (p.map (initLastEquiv n X)).map Prod.snd b = 0 := hsnd.symm ▸ hb
    rw [dite_eq_right (not_not.mpr hb'), dite_eq_right (not_not.mpr hb), map_fst_map_initLastEquiv]
  · have hb' : (p.map (initLastEquiv n X)).map Prod.snd b ≠ 0 := hsnd.symm ▸ hb
    rw [dite_eq_left hb', dite_eq_left hb,
      map_equiv_fiberCond (initLastEquiv n X) p Prod.snd b hb' hb, PMF.map_comp]; rfl
/-- **Equation (11) (`\label{eq:MIgenformula}`)**:
$I(X^{n+1}; Y^{n+1}) = I(X^n; Y^n) + I(X_{n+1}; Y_{n+1}) - I(Y^n; Y_{n+1})$. -/
theorem channelMutualInfo_dmcExtend_succ {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF (Fin (n + 1) → X)) (W : DiscreteChannel X Y) :
    channelMutualInfo p (dmcExtend (n + 1) W) = channelMutualInfo (p.map Fin.init) (dmcExtend n W) +
        channelMutualInfo (p.map (fun x ↦ x (Fin.last n))) W -
        channelMutualInfo (channelOutputPMF (p.map Fin.init) (dmcExtend n W))
          (channelComp (posteriorLastInputChannel n p W) W) := by
  rw [channelMutualInfo_dmcExtend_succ_eq_prodChannel, channelMutualInfo_prodChannel,
    map_fst_map_initLastEquiv, map_snd_map_initLastEquiv, posteriorLastInputChannel]
/-- **Equation (16) (`\label{eq:MIdiff}`)**: $I(Y^n; X_{n+1}) = I(X^n; Y^n) - I(X^n; Y^n \mid
X_{n+1})$. -/
theorem channelMutualInfo_posteriorLastInputChannel {X Y : Type*} [Fintype X] [Fintype Y]
    (n : ℕ) (p : PMF (Fin (n + 1) → X)) (W : DiscreteChannel X Y) :
    channelMutualInfo (channelOutputPMF (p.map Fin.init) (dmcExtend n W))
        (posteriorLastInputChannel n p W) =
      channelMutualInfo (p.map Fin.init) (dmcExtend n W) -
        ∑ b : X, (p.map (fun x ↦ x (Fin.last n)) b).toReal *
          channelMutualInfo (condInitPMF p b) (dmcExtend n W) := by
  simpa [posteriorLastInputChannel, condInitPMF] using
    channelMutualInfo_posteriorSndChannel (p.map (initLastEquiv n X)) (dmcExtend n W)
/-- **Memoryless BEC mutual information recursion** (Eq. (12) + Eq. (16)). -/
theorem becMutualInfo_succ (n : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (p : PMF (Fin (n + 1) → ZMod 2)) : becMutualInfo (n + 1) η hη0 hη1 p =
      (1 - η) * becMutualInfo n η hη0 hη1 (p.map Fin.init) +
        channelMutualInfo (p.map (fun x ↦ x (Fin.last n))) (becChannel η hη0 hη1) +
        η * ∑ b : ZMod 2, (p.map (fun x ↦ x (Fin.last n)) b).toReal *
          becMutualInfo n η hη0 hη1 (condInitPMF p b) := by
  simp only [becMutualInfo_def]; rw [channelMutualInfo_dmcExtend_succ,
    channelMutualInfo_channelComp_becChannel, channelMutualInfo_posteriorLastInputChannel]; ring
/-- **Memoryless BSC mutual information recursion** (Eq. (13)–(15), `\label{eq:BSCn2}`). -/
theorem bscMutualInfo_succ_ge (n : ℕ) (t : ℝ) (p : PMF (Fin (n + 1) → ZMod 2)) :
    (1 - bscSdpiCoeff t) * bscMutualInfo n t (p.map Fin.init) +
        channelMutualInfo (p.map (fun x ↦ x (Fin.last n))) (bscChannel t) +
        bscSdpiCoeff t * ∑ b : ZMod 2, (p.map (fun x ↦ x (Fin.last n)) b).toReal *
          bscMutualInfo n t (condInitPMF p b) ≤ bscMutualInfo (n + 1) t p := by
  simp only [bscMutualInfo_def]; rw [channelMutualInfo_dmcExtend_succ]
  have hsdpi := channelMutualInfo_channelComp_bscChannel_le
    (channelOutputPMF (p.map Fin.init) (dmcExtend n (bscChannel t)))
    (posteriorLastInputChannel n p (bscChannel t)) t
  rw [channelMutualInfo_posteriorLastInputChannel] at hsdpi; linarith
/-- Every fiber `condInitPMF (shiftedLinearCodePMF C u) b` is a shifted linear code PMF. -/
theorem exists_shiftedLinearCodePMF_condInitPMF {n : ℕ} (C : LinearCode (ZMod 2) (Fin (n + 1)))
    (u : Fin (n + 1) → ZMod 2) (b : ZMod 2) :
    ∃ (C' : LinearCode (ZMod 2) (Fin n)) (u' : Fin n → ZMod 2),
      condInitPMF (shiftedLinearCodePMF C u) b = shiftedLinearCodePMF C' u' := by
  rw [condInitPMF_eq_ite]
  by_cases hb : (shiftedLinearCodePMF C u).map (fun x ↦ x (Fin.last n)) b = 0
  · rw [dite_eq_right (not_not.mpr hb)]
    exact ⟨C.map (initLinearMap n), Fin.init u, map_init_shiftedLinearCodePMF C u⟩
  · rw [dite_eq_left hb]; obtain ⟨c₀, hc₀, hcb⟩ := exists_codeword_last_eq_of_map_ne_zero C u b hb
    exact ⟨(C ⊓ LinearMap.ker (lastLinearMap n)).map (initLinearMap n), Fin.init (c₀ + u),
      map_init_fiberCond_last_shiftedLinearCodePMF C u b hb hc₀ hcb⟩
/-- **Theorem 1 (`\label{thm:main}`, Eq. (8))**: for every binary linear code
$C \subseteq \{0, 1\}^n$, shift $u \in \{0, 1\}^n$, and capacity $t \in [0, 1]$,
$\alpha_t \cdot I_{\mathrm{BEC}}^{(\eta_t)}(X^n_{C, u}; Y^n) \le
I_{\mathrm{BSC}}^{(t)}(X^n_{C, u}; Y^n)$. -/
theorem bscMutualInfo_shiftedLinearCodePMF_ge {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (u : Fin n → ZMod 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bscCapSdpiRatio t *
      becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
        (shiftedLinearCodePMF C u) ≤ bscMutualInfo n t (shiftedLinearCodePMF C u) := by
  induction n with
  | zero => simp [becMutualInfo_def, bscMutualInfo_def]
  | succ m ih =>
    let p := shiftedLinearCodePMF C u
    have hinit : bscCapSdpiRatio t * becMutualInfo m (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t)
        (bscSdpiCoeff_le_one t) (p.map Fin.init) ≤ bscMutualInfo m t (p.map Fin.init) := by
      dsimp [p]; rw [map_init_shiftedLinearCodePMF]; exact ih (C.map (initLinearMap m)) (Fin.init u)
    have hlast := channelMutualInfo_coord_shiftedLinearCodePMF_ge C u (Fin.last m) ht0 ht1
    have hsum : bscCapSdpiRatio t * (∑ b : ZMod 2, (p.map (fun x ↦ x (Fin.last m)) b).toReal *
        becMutualInfo m (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
          (condInitPMF p b)) ≤ ∑ b : ZMod 2, (p.map (fun x ↦ x (Fin.last m)) b).toReal *
            bscMutualInfo m t (condInitPMF p b) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b _ ↦ ?_
      obtain ⟨C', u', hC'⟩ := exists_shiftedLinearCodePMF_condInitPMF C u b
      rw [← mul_left_comm, hC']; exact mul_le_mul_of_nonneg_left (ih C' u') ENNReal.toReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left hinit (sub_nonneg.mpr (bscSdpiCoeff_le_one t))
    have h3 := mul_le_mul_of_nonneg_left hsum (bscSdpiCoeff_nonneg t)
    have hbec := congrArg (bscCapSdpiRatio t * ·) (becMutualInfo_succ m (bscSdpiCoeff t)
      (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t) p)
    have hbsc := bscMutualInfo_succ_ge m t p; linarith
/-- **Theorem 1 (`\label{thm:main}`, Eq. (8), ratio form)**:
$I_{\mathrm{BSC}}^{(t)}(X^n_{C, u}; Y^n) \ge t \cdot I_{\mathrm{BEC}}^{(\eta_t)}(X^n_{C, u}; Y^n)
/ \eta_t = \alpha_t \cdot I_{\mathrm{BEC}}^{(\eta_t)}(X^n_{C, u}; Y^n)$. -/
theorem thm_main {n : ℕ} (C : LinearCode (ZMod 2) (Fin n)) (u : Fin n → ZMod 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
        (shiftedLinearCodePMF C u) / bscSdpiCoeff t) ≤
      bscMutualInfo n t (shiftedLinearCodePMF C u) ∧
    t * (becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
        (shiftedLinearCodePMF C u) / bscSdpiCoeff t) =
      bscCapSdpiRatio t * becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t)
        (bscSdpiCoeff_le_one t) (shiftedLinearCodePMF C u) := by
  have heq : t * (becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
      (shiftedLinearCodePMF C u) / bscSdpiCoeff t) = bscCapSdpiRatio t * becMutualInfo n
        (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
        (shiftedLinearCodePMF C u) := by rw [bscCapSdpiRatio_def]; ring
  exact ⟨heq.trans_le (bscMutualInfo_shiftedLinearCodePMF_ge C u ht0 ht1), heq⟩
/-- **Remark 1 (Eq. (9))**: $I_{\mathrm{BEC}}^{(\eta_t)}(X^n_{C, u}; Y^n) / (n \eta_t) \le
I_{\mathrm{BSC}}^{(t)}(X^n_{C, u}; Y^n) / (n t)$. -/
theorem remark1_capacity_fraction_ge {n : ℕ} (C : LinearCode (ZMod 2) (Fin n))
    (u : Fin n → ZMod 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    becMutualInfo n (bscSdpiCoeff t) (bscSdpiCoeff_nonneg t) (bscSdpiCoeff_le_one t)
        (shiftedLinearCodePMF C u) / ((n : ℝ) * bscSdpiCoeff t) ≤
      bscMutualInfo n t (shiftedLinearCodePMF C u) / ((n : ℝ) * t) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos; · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hdiv := (le_div_iff₀ ht_pos).mpr ((mul_comm _ t).trans_le (thm_main C u ht0 ht1).1)
  rw [mul_comm (n : ℝ), mul_comm (n : ℝ), ← div_div, ← div_div]
  exact div_le_div_of_nonneg_right hdiv hn_pos.le

end Papers.arxiv_2401_14710
end

