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
public import Papers.arxiv_2402_09994.GaleDemand
public import Papers.arxiv_2402_09994.GaleDuality
public import Papers.arxiv_2402_09994.Separable
public import Papers.arxiv_2402_09994.NetworkUtility
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Substitutes Counterexamples and Tightness Constructions (`arxiv-2402.09994`)

Uniqueness of maximum Nash welfare utility profiles (`eq_utility_of_isMaxNashWelfare`), the
Section 2.4 Remark 2.15 capped-sum $(\Sigma)$ remark (`sec2Remark_*`), the Section 5 tight
factor-1/2 example (`exA9_*`), and Appendix E Examples E.5--E.7 (`exA8_*`, `exA10_*`,
`exA11_*`).

## Main declarations

- **MNW uniqueness and network helpers**: `eq_utility_of_isMaxNashWelfare`,
  `isUtilityFun_sum_bool_min_one`, `cappedSum_isGeneralizedNetworkUtility`.
- **Non-Gale-substitutes CE vs MNW gap (Example E.5, `example:non-gale`)**: `ExA8Agent`,
  `ExA8Good`, `exA8Market`, `exA8Market_isThriftyCompetitiveEquilibrium`,
  `exA8Market_mnw_utility_lt`, `exA8_nonGale_thriftyCE_mnw_gap`,
  `exA8_footnote_intermediate_counterexample`.
- **Factor-1/2 tightness (`setting.tex`, Section 5)**: `exA9Market`, `exA9CEAlloc`,
  `exA9CEPrice`, `exA9MNWAlloc`, `exA9_tight_main_result`.
- **Satiable Leontief-free $(\Sigma)$ failure (Remark 2.15 & Example E.6,
  `exp:leontief-free-satiated`)**: `sec2Remark_max_not_isUtilityFun`, `sec2RemarkUtil`,
  `sec2Remark_min_not_isSigmaGaleSubstitutes`, `exA10Market`, `exA10CEAlloc`, `exA10CEPrice`,
  `exA10MNWAlloc`, `exA10_leontiefFree_violates_sigma_and_ce_bound`.
- **Matching utility violation of Gale-substitutes (Example E.7, `exp:matching`)**:
  `matchingUtil3`, `matchingUtil3_eq`, `galeDemandSet_matchingUtil3_q`,
  `galeDemandSet_matchingUtil3_q'`, `not_isGaleSubstitutes_matchingUtil3`,
  `exA11_matching_violates_galeSubstitutes`.

## Source correspondence

- `setting.tex`, Section 2.4 Remark 2.15 (lines 215--217):
  `sec2Remark_*`.
- `setting.tex`, Section 5
  (`\label{sec:agentwise_utility_guarantee}`, lines 407--418): `exA9_*`.
- `examples.tex`, Appendix E:
  Example E.5 (`\label{example:non-gale}`, lines 125--159, `exA8_*`),
  Example E.6 (`\label{exp:leontief-free-satiated}`, lines 164--177, `exA10_*`), and
  Example E.7 (`\label{exp:matching}`, lines 181--185, `exA11_*`).

## Formalization notes

- `setting.tex` (`arXiv:2402.09994v3`, Section 2.4 Remark 2.15, line 216): prints
  $\max\{x_1 + x_2, 1\}$ (`sec2Remark_max_not_isUtilityFun`) instead of $\min\{x_1 + x_2, 1\}$
  (`sec2Remark_min_not_isSigmaGaleSubstitutes`).
- `examples.tex` (`arXiv:2402.09994v3`, line 150, fn. 4):
  intermediate inequality $(n + 1)k / (1 + k - k/n - k^2/n) \ge nk$ fails at $n = 9, k = 1/3$
  (`exA8_footnote_intermediate_counterexample`), while the derivative bound holds.
-/
@[expose] public section
open Filter
open scoped Topology
namespace Papers.arxiv_2402_09994
/-! ### 1. Uniqueness of MNW utility profiles and shared helpers -/
/-- Any two maximum Nash welfare allocations induce identical utilities for every agent. -/
theorem eq_utility_of_isMaxNashWelfare {A M : Type*} [Fintype A] [Fintype M]
    {FM : FisherMarket A M} {y₁ y₂ : A → M → ℝ} (hy₁ : FM.IsMaxNashWelfare y₁)
    (hy₂ : FM.IsMaxNashWelfare y₂) : ∀ i, FM.u i (y₁ i) = FM.u i (y₂ i) := by
  obtain ⟨⟨h1n, h1s⟩, h1p, h1m⟩ := (isMaxNashWelfare_iff_isEGOptimal FM).mp hy₁
  obtain ⟨⟨h2n, h2s⟩, h2p, h2m⟩ := (isMaxNashWelfare_iff_isEGOptimal FM).mp hy₂
  let z : A → M → ℝ := fun k ↦ (1 / 2 : ℝ) • y₁ k + (1 / 2 : ℝ) • y₂ k
  have hzc (k) : (1 / 2 : ℝ) * FM.u k (y₁ k) + (1 / 2 : ℝ) * FM.u k (y₂ k) ≤ FM.u k (z k) := by
    simpa only [smul_eq_mul] using (FM.u_util k).concaveOn.2
      (h1n k) (h2n k) (by norm_num) (by norm_num) (by norm_num)
  have hlog (k) := Real.log_le_log (by linarith [h1p k, h2p k]) (hzc k); intro i; by_contra hne
  have hc0 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hs := strictConcaveOn_log_Ioi.2 (h1p i) (h2p i) hne (by norm_num) (by norm_num) hc0
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (f := fun k ↦ FM.b k * ((1 / 2 : ℝ) *
      Real.log (FM.u k (y₁ k)) + (1 / 2 : ℝ) * Real.log (FM.u k (y₂ k))))
    (g := fun k ↦ FM.b k * Real.log (FM.u k (z k))) (fun k _ ↦ by
      have hca := strictConcaveOn_log_Ioi.concaveOn.2 (h1p k) (h2p k) (by norm_num)
        (by norm_num) hc0; simp only [smul_eq_mul] at hca
      exact mul_le_mul_of_nonneg_left (hca.trans (hlog k)) (FM.b_pos k).le)
    ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hs.trans_le (hlog i)) (FM.b_pos i)⟩
  simp only [mul_add, mul_left_comm _ (1 / 2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← egLogObj_def] at hlt
  have hzf : IsFeasibleAllocation z := ⟨fun k ↦ convex_nonnegOrthant M (h1n k) (h2n k)
    (by norm_num) (by norm_num) hc0, fun j ↦ by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]; linarith [h1s j, h2s j]⟩
  linarith [h2m y₁ ⟨h1n, h1s⟩ h1p, h1m y₂ ⟨h2n, h2s⟩ h2p, h1m z hzf fun k ↦
    (by linarith [h1p k, h2p k] : (0 : ℝ) < _).trans_le (hzc k)]
private lemma concave_min_step {a b x₁ x₂ y₁ y₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * min x₁ y₁ + b * min x₂ y₂ ≤ min (a * x₁ + b * x₂) (a * y₁ + b * y₂) :=
  le_min (by nlinarith [min_le_left x₁ y₁, min_le_left x₂ y₂])
    (by nlinarith [min_le_right x₁ y₁, min_le_right x₂ y₂])
private lemma gale_slack {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} {q y : M → ℝ} {b U : ℝ}
    (hb : 0 < b) (hy : y ∈ nonnegOrthant M) (huy : u y = U) (hU : 0 < U)
    (hsl : ∀ z ∈ nonnegOrthant M, b * (u z - U) ≤ U * (q ⬝ᵥ z - q ⬝ᵥ y)) :
    y ∈ galeDemandSet u q b := mem_galeDemandSet_iff.mpr ⟨hy, huy ▸ hU, fun z hz huz ↦ by
  have hl := Real.log_le_sub_one_of_pos (div_pos huz hU)
  rw [Real.log_div huz.ne' hU.ne', div_sub_one hU.ne'] at hl
  have := (mul_le_mul_of_nonneg_left hl hb.le).trans ((mul_div_assoc b (u z - U) U).symm.trans_le
    ((div_le_iff₀' hU).mpr (hsl z hz))); rw [galeObj_def, galeObj_def, huy]; linarith⟩
private lemma gale_singleton {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} {q y : M → ℝ} {b U : ℝ}
    (hb : 0 < b) (hy : y ∈ nonnegOrthant M) (huy : u y = U) (hU : 0 < U)
    (hsl : ∀ z ∈ nonnegOrthant M, b * (u z - U) ≤ U * (q ⬝ᵥ z - q ⬝ᵥ y))
    (heq : ∀ z ∈ nonnegOrthant M, u z = U → q ⬝ᵥ z ≤ q ⬝ᵥ y → z = y) :
    galeDemandSet u q b = {y} := Set.Subset.antisymm (fun z hz ↦ Set.mem_singleton_iff.mpr <| by
  have hobj := hz.2.2 y hy (huy ▸ hU); rw [galeObj_def, galeObj_def, huy] at hobj
  have hu_eq : u z = U := by_contra fun hne ↦ by
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hz.2.1 hU) fun h ↦ hne ((div_eq_one_iff_eq
      hU.ne').mp h); rw [Real.log_div hz.2.1.ne' hU.ne', div_sub_one hU.ne'] at hlt
    linarith [(mul_lt_mul_of_pos_left hlt hb).trans_le ((mul_div_assoc b (u z - U)
      U).symm.trans_le ((div_le_iff₀' hU).mpr (hsl z hz.1)))]
  rw [hu_eq] at hobj; exact heq z hz.1 hu_eq (by linarith))
  (Set.singleton_subset_iff.mpr (gale_slack hb hy huy hU hsl))
private lemma mnw_of_gale {A M : Type*} [Fintype A] [Fintype M] {FM : FisherMarket A M}
    {y : A → M → ℝ} {q : M → ℝ} (hy_nn : ∀ i, y i ∈ nonnegOrthant M)
    (hy_sum : ∀ j, ∑ i, y i j = 1) (hq_nn : q ∈ nonnegOrthant M)
    (hy_dem : ∀ i, y i ∈ galeDemandSet (FM.u i) q (FM.b i)) : FM.IsMaxNashWelfare y := by
  refine (isMaxNashWelfare_iff_isEGOptimal FM).mpr ⟨⟨hy_nn, fun j ↦ (hy_sum j).le⟩,
    fun i ↦ (hy_dem i).2.1, fun z hzf hzp ↦ (egLogObj_le_galeDualFun hzf hzp
      (mem_galeDualDomain_iff.mpr ⟨hq_nn, fun i ↦ mem_galePriceDomain_iff.mpr ⟨hq_nn, FM.b i,
        FM.b_pos i, _, fun _ ⟨w, ⟨hn, hp⟩, h⟩ ↦ h ▸ (hy_dem i).2.2 w hn hp⟩⟩)).trans_eq ?_⟩
  rw [galeDualFun_def, show ∑ i, galeDualTerm (FM.u i) q (FM.b i) = FM.egLogObj y - ∑ i, q ⬝ᵥ y i
    by rw [egLogObj_def, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦
      (galeObj_eq_of_mem_galeDemandSet (hy_dem i)).symm, show ∑ j, q j = ∑ i, q ⬝ᵥ y i by
    simp only [dotProduct]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hy_sum j, mul_one]]; ring
/-- Unit-capped subset-sum utility `x ↦ ∑ j, if P j then min (x j) 1 else 0` is a utility. -/
theorem isUtilityFun_sum_bool_min_one {M : Type*} [Fintype M] (P : M → Bool)
    (hne : ∃ j, P j = true) : IsUtilityFun (fun x : M → ℝ ↦ ∑ j, if P j then min (x j) 1
    else 0) := isUtilityFun_of_separable (v := fun (j : M) r ↦ if P j then min r 1 else 0)
  (fun j ↦ by cases P j <;> simp) (fun j ↦ by
    cases P j
    · simpa using concaveOn_const (0 : ℝ) (convex_Ici 0)
    · exact ⟨convex_Ici 0, fun _ _ _ _ _ _ ha hb hab ↦ by
        simpa only [↓reduceIte, smul_eq_mul] using
          (concave_min_step ha hb).trans_eq (by rw [← add_mul, hab, one_mul])⟩)
  (fun j ↦ by
    cases P j
    · simpa using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)).continuousOn
    · simpa using (continuous_id.min continuous_const).continuousOn)
  (fun j _ _ _ _ hxy ↦ by cases P j <;> simp [min_le_min_right 1 hxy])
  ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, Finset.sum_pos' (fun j _ ↦ by cases P j <;> norm_num)
    ⟨hne.choose, Finset.mem_univ _, by simp [hne.choose_spec]⟩⟩
private lemma bool_min_one_gale {M : Type*} [Fintype M] {u : (M → ℝ) → ℝ} {q y : M → ℝ} {U : ℝ}
    (P : M → Bool) (hu : ∀ z, u z = ∑ j, if P j then min (z j) 1 else 0)
    (hq : q ∈ nonnegOrthant M) (hy : y ∈ nonnegOrthant M) (huy : u y = U) (hU : 0 < U)
    (hqy : q ⬝ᵥ y = 1) (hP : ∀ j, P j = true → U * q j = 1) : y ∈ galeDemandSet u q 1 :=
  gale_slack zero_lt_one hy huy hU fun z hz ↦ by
    rw [one_mul, hqy, hu z, mul_sub, mul_one, sub_le_sub_iff_right, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; cases h : P j <;> [simpa [h] using mul_nonneg hU.le
      (mul_nonneg (hq j) (hz j)); simpa [h] using (min_le_left (z j) 1).trans_eq (by
      rw [← mul_assoc, hP j h, one_mul])]
private lemma sum_fin_const_off1 {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℝ) (c : ℝ)
    (hf : ∀ j : Fin n, j.val ≠ 0 → f j = c) :
    ∑ j : Fin n, f j = f ⟨0, by omega⟩ + ((n : ℝ) - 1) * c := by
  rcases n with _ | m <;> [omega; rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun k _ ↦
    hf k.succ (by simp [Fin.val_succ])]]; simp [Nat.cast_add]
/-- Capped total-sum utility `x ↦ min (∑ j, x j) C` is a generalized network utility function. -/
theorem cappedSum_isGeneralizedNetworkUtility {M : Type*} [Fintype M] (hne : Nonempty M)
    {C : ℝ} (hC : 0 < C) : IsGeneralizedNetworkUtility (fun x : M → ℝ ↦ min (∑ j, x j) C) :=
  (leontiefFreeUtility_isGeneralizedNetworkUtility (M := M) (K := Unit) (fun _ _ ↦ 1) (fun _ ↦ C)
    (fun _ _ ↦ zero_le_one) (fun _ ↦ hC.le) ⟨hne.some, (), zero_lt_one, hC⟩).of_eq_on
    fun x hx ↦ le_antisymm (le_csSup ⟨C, fun _ ⟨_, _, _, hl, _, hu, h⟩ ↦ h ▸ by
      simpa [hu ()] using hl ()⟩ <| by
      set S := ∑ m, x m; set θ := min 1 (C / S)
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ hx _
      have hθS : θ * S = min S C := (eq_or_lt_of_le hS0).elim (fun h ↦ by simp [← h, hC.le])
        fun h ↦ by rw [min_mul_of_nonneg _ _ h.le, one_mul, div_mul_cancel₀ _ h.ne']
      exact ⟨fun _ ↦ min S C, fun j _ ↦ θ * x j, fun j _ ↦ mul_nonneg (le_min zero_le_one
        (div_nonneg hC.le hS0)) (hx j),
        fun _ ↦ by simpa only [one_mul, ← Finset.mul_sum] using hθS.trans_le (min_le_right S C),
        fun j ↦ by simpa using mul_le_of_le_one_left (hx j) (min_le_left 1 (C / S)),
        fun _ ↦ by simpa only [one_mul, ← Finset.mul_sum] using hθS.symm, by simp⟩)
      (csSup_le ⟨0, 0, 0, fun _ _ ↦ le_rfl, fun _ ↦ by simp [hC.le], fun _ ↦ by simp [hx _],
        fun _ ↦ by simp, by simp⟩ fun _ ⟨_, z, _, hl, hzx, hu, he⟩ ↦ by
        rw [← he, Fintype.sum_unique, hu ()]; simp only [one_mul]
        exact le_min (Finset.sum_le_sum fun j _ ↦ by simpa using hzx j) (by simpa using hl ()))
/-! ### 2. General concave utilities: thrifty CE vs MNW gap -/
/-- Agent index type for the `1 + n^2 + n` agent non-Gale-substitutes market family. -/
abbrev ExA8Agent (n : ℕ) : Type := Unit ⊕ (Fin n × Fin n) ⊕ Fin n
/-- Good index type for the `1 + n + n^2 + n` good non-Gale-substitutes market family. -/
abbrev ExA8Good (n : ℕ) : Type := Unit ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ Fin n
private lemma exA8_sum_agent {n : ℕ} (f : ExA8Agent n → ℝ) : ∑ i, f i = f (.inl ()) +
    (∑ s, ∑ t, f (.inr (.inl (s, t)))) + ∑ s, f (.inr (.inr s)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]; ring
private lemma exA8_sum_good {n : ℕ} (f : ExA8Good n → ℝ) : ∑ j, f j = f (.inl ()) +
    (∑ s, f (.inr (.inl s))) + (∑ s, ∑ t, f (.inr (.inr (.inl (s, t))))) +
    ∑ s, f (.inr (.inr (.inr s))) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique]; ring
/-- Utility profile of Type-A, Type-B, and Type-C agents in the `n`-parameter market family. -/
noncomputable def exA8Util (n : ℕ) : ExA8Agent n → (ExA8Good n → ℝ) → ℝ
  | .inl (), x => min (x (.inl ())) 1 + ∑ s : Fin n, min (x (.inr (.inl s))) 1
  | .inr (.inl (s, t)), x => min (x (.inr (.inl s)) + (n : ℝ) / ((n : ℝ) + 1))
      (x (.inr (.inr (.inl (s, t)))))
  | .inr (.inr s), x => min (x (.inr (.inr (.inr s)))) 1 +
      ∑ t : Fin n, min (x (.inr (.inr (.inl (s, t))))) 1
@[simp, grind =] theorem exA8Util_inl (n : ℕ) (x : ExA8Good n → ℝ) : exA8Util n (.inl ()) x =
    min (x (.inl ())) 1 + ∑ s : Fin n, min (x (.inr (.inl s))) 1 := rfl
@[simp, grind =] theorem exA8Util_inr_inl (n : ℕ) (s t : Fin n) (x : ExA8Good n → ℝ) :
    exA8Util n (.inr (.inl (s, t))) x = min (x (.inr (.inl s)) + (n : ℝ) / ((n : ℝ) + 1))
      (x (.inr (.inr (.inl (s, t))))) := rfl
@[simp, grind =] theorem exA8Util_inr_inr (n : ℕ) (s : Fin n) (x : ExA8Good n → ℝ) :
    exA8Util n (.inr (.inr s)) x = min (x (.inr (.inr (.inr s)))) 1 +
      ∑ t : Fin n, min (x (.inr (.inr (.inl (s, t))))) 1 := rfl
private def exA8PA (n : ℕ) : ExA8Good n → Bool | .inl () | .inr (.inl _) => true | _ => false
private def exA8PC (n : ℕ) (s : Fin n) : ExA8Good n → Bool
  | .inr (.inr (.inr s')) | .inr (.inr (.inl (s', _))) => s' == s | _ => false
private lemma exA8Util_eq_PA (n : ℕ) (x : ExA8Good n → ℝ) : exA8Util n (.inl ()) x =
    ∑ j, if exA8PA n j then min (x j) 1 else 0 := by simp [exA8PA, Fintype.sum_sum_type]
private lemma exA8Util_eq_PC (n : ℕ) (s : Fin n) (x : ExA8Good n → ℝ) :
    exA8Util n (.inr (.inr s)) x = ∑ j, if exA8PC n s j then min (x j) 1 else 0 := by
  simp only [exA8Util_inr_inr, exA8PC, Fintype.sum_sum_type, Fintype.sum_prod_type, beq_iff_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Bool.false_eq_true, zero_add,
    Finset.sum_const_zero]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, add_comm]
/-- Each agent's utility in `exA8Util n` satisfies `IsUtilityFun`. -/
theorem isUtilityFun_exA8Util (n : ℕ) (i : ExA8Agent n) : IsUtilityFun (exA8Util n i) := by
  rcases i with ⟨⟨⟩⟩ | ⟨⟨s, t⟩ | s⟩
  · exact (funext (exA8Util_eq_PA n)) ▸ isUtilityFun_sum_bool_min_one _ ⟨.inl (), rfl⟩
  · set c : ℝ := (n : ℝ) / ((n : ℝ) + 1)
    exact ⟨by change min ((0 : ℝ) + c) 0 = 0; simp [show 0 ≤ c by positivity],
      ⟨convex_nonnegOrthant _, fun x _ y _ a b ha hb hab ↦ by
        simpa only [exA8Util_inr_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          (concave_min_step ha hb).trans_eq (by congr 1; linear_combination c * hab)⟩,
      (((continuous_apply (.inr (.inl s) : ExA8Good n)).add continuous_const).min
        (continuous_apply (.inr (.inr (.inl (s, t))) : ExA8Good n))).continuousOn,
      fun x _ y _ hxy ↦ min_le_min (by linarith [hxy (.inr (.inl s))]) (hxy _),
      ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, lt_min (by positivity) zero_lt_one⟩⟩
  · exact (funext (exA8Util_eq_PC n s)) ▸
      isUtilityFun_sum_bool_min_one _ ⟨.inr (.inr (.inr s)), by simp [exA8PC]⟩
/-- Unit-budget Fisher market instance with `1 + n^2 + n` agents and `1 + n + n^2 + n` goods. -/
noncomputable def exA8Market (n : ℕ) (_hn : 2 ≤ n) : FisherMarket (ExA8Agent n) (ExA8Good n) where
  u := exA8Util n; b _ := 1; u_util := isUtilityFun_exA8Util n; b_pos _ := zero_lt_one
/-- Thrifty competitive equilibrium allocation for `exA8Market`. -/
noncomputable def exA8CEAlloc (n : ℕ) : ExA8Agent n → ExA8Good n → ℝ
  | .inl (), .inl () | .inl (), .inr (.inl _) => 1
  | .inr (.inl (s, t)), .inr (.inr (.inl (s', t'))) =>
      if s = s' then (if t = t' then (n : ℝ) / ((n : ℝ) + 1) else 0) else 0
  | .inr (.inr s), .inr (.inr (.inr s')) => if s = s' then 1 else 0
  | .inr (.inr s), .inr (.inr (.inl (s', _))) => if s = s' then 1 / ((n : ℝ) + 1) else 0
  | _, _ => 0
/-- Thrifty competitive equilibrium price vector for `exA8Market`. -/
noncomputable def exA8CEPrice (n : ℕ) : ExA8Good n → ℝ
  | .inr (.inr (.inl _)) => ((n : ℝ) + 1) / (n : ℝ) | _ => 0
/-- `(exA8CEAlloc n, exA8CEPrice n)` is a thrifty CE with Type-A utility `n + 1`. -/
theorem exA8Market_isThriftyCompetitiveEquilibrium {n : ℕ} (hn : 2 ≤ n) :
    (exA8Market n hn).IsThriftyCompetitiveEquilibrium (exA8CEAlloc n) (exA8CEPrice n) ∧
      (exA8Market n hn).u (.inl ()) (exA8CEAlloc n (.inl ())) = (n : ℝ) + 1 := by
  let FM := exA8Market n hn; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := (n : ℝ) / ((n : ℝ) + 1); have hc_pos : 0 < c := div_pos hn_pos (by positivity)
  have hpn : exA8CEPrice n ∈ nonnegOrthant (ExA8Good n) :=
    fun j ↦ by rcases j with ⟨⟨⟩⟩ | ⟨_ | ⟨_ | _⟩⟩ <;> dsimp [exA8CEPrice] <;> positivity
  have hdp (z : ExA8Good n → ℝ) : exA8CEPrice n ⬝ᵥ z =
      (((n : ℝ) + 1) / n) * ∑ s, ∑ t, z (.inr (.inr (.inl (s, t)))) := by
    simp only [dotProduct]; rw [exA8_sum_good]; simp [exA8CEPrice, Finset.mul_sum]
  have huA : FM.u (.inl ()) (exA8CEAlloc n (.inl ())) = (n : ℝ) + 1 :=
    by simp [FM, exA8Market, exA8CEAlloc]; ring
  have hBC {i : ExA8Agent n} (hi : i ≠ .inl ()) : exA8CEPrice n ⬝ᵥ exA8CEAlloc n i = 1 ∧
      ∀ z ∈ nonnegOrthant (ExA8Good n), FM.u i z - FM.u i (exA8CEAlloc n i) ≤
        c * (exA8CEPrice n ⬝ᵥ z - 1) := by
    have hrow {z : ExA8Good n → ℝ} (hz : z ∈ nonnegOrthant _) (s : Fin n) :
        ∑ t, z (.inr (.inr (.inl (s, t)))) ≤ c * (exA8CEPrice n ⬝ᵥ z) := (Finset.single_le_sum
      (fun s' _ ↦ Finset.sum_nonneg fun t' _ ↦ hz (.inr (.inr (.inl (s', t')))))
      (Finset.mem_univ s)).trans_eq (by rw [hdp]; dsimp [c]; field_simp)
    rcases i with ⟨⟨⟩⟩ | ⟨⟨s, t⟩ | s⟩; · exact absurd rfl hi
    · refine ⟨by rw [hdp]; simp [exA8CEAlloc]; field_simp, fun z hz ↦ ?_⟩
      simp only [FM, exA8Market, exA8Util_inr_inl, exA8CEAlloc, ↓reduceIte, zero_add, min_self]
      linarith [(min_le_right (z (.inr (.inl s)) + c) _).trans ((Finset.single_le_sum (fun t' _ ↦
        hz (.inr (.inr (.inl (s, t'))))) (Finset.mem_univ t)).trans (hrow hz s))]
    · refine ⟨by rw [hdp]; simp [exA8CEAlloc, div_eq_mul_inv]; field_simp, fun z hz ↦ ?_⟩
      have huC : FM.u (.inr (.inr s)) (exA8CEAlloc n (.inr (.inr s))) = 1 + c := by
        simp only [FM, exA8Market, exA8Util_inr_inr, exA8CEAlloc, ↓reduceIte, min_self,
          min_eq_left ((div_le_one (by positivity)).mpr (by linarith) : 1 / ((n : ℝ) + 1) ≤ 1),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, c]
      rw [huC]; dsimp only [FM, exA8Market]; rw [exA8Util_inr_inr]
      linarith [min_le_right (z (.inr (.inr (.inr s)))) 1, (Finset.sum_le_sum fun t _ ↦
        min_le_left (z (.inr (.inr (.inl (s, t))))) 1).trans (hrow hz s)]
  have hdem (i) : exA8CEAlloc n i ∈ demandSet (FM.u i) (exA8CEPrice n) (FM.b i) := by
    have hx_nn : exA8CEAlloc n i ∈ nonnegOrthant (ExA8Good n) := fun j ↦ by
      rcases i with ⟨⟨⟩⟩ | ⟨⟨s, t⟩ | s⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨_ | ⟨⟨_, _⟩ | _⟩⟩ <;>
        dsimp [exA8CEAlloc] <;> (try split_ifs) <;> positivity
    by_cases hi : i = .inl ()
    · subst hi; refine mem_demandSet_iff.mpr ⟨hx_nn, by rw [hdp]; simp [FM, exA8Market,
        exA8CEAlloc], fun z _ _ ↦ ?_⟩; rw [huA]; dsimp only [FM, exA8Market]; rw [exA8Util_inl]
      linarith [min_le_right (z (.inl ())) 1, (Finset.sum_le_sum fun s' _ ↦
        min_le_right (z (.inr (.inl s'))) 1).trans_eq (by simp : (∑ _ : Fin n, (1 : ℝ)) = n)]
    · exact mem_demandSet_iff.mpr ⟨hx_nn, (hBC hi).1.le, fun z hzn hzb ↦ by
        dsimp [FM, exA8Market] at hzb; linarith [(hBC hi).2 z hzn,
          mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr hzb)]⟩
  have hcl (j) : ∑ i, exA8CEAlloc n i j = 1 := by
    rw [exA8_sum_agent]
    rcases j with ⟨⟨⟩⟩ | ⟨s | ⟨⟨s, t⟩ | s⟩⟩ <;> simp [exA8CEAlloc]; field_simp
  refine ⟨⟨⟨hpn, hdem, fun j ↦ (hcl j).le, fun j _ ↦ hcl j⟩, fun i z hz ↦ ?_⟩, huA⟩
  by_cases hi : i = .inl ()
  · subst hi; rw [hdp]; simp only [exA8CEAlloc, Finset.sum_const_zero, mul_zero]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpn j) (hz.1 j)
  · rw [(hBC hi).1]; exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (by linarith [hz.2.2 _ (hdem i).1 (hdem i).2.1, (hBC hi).2 z hz.1]) hc_pos)
private noncomputable def exA8Param (n : ℕ) (k : ℝ) : ExA8Agent n → ExA8Good n → ℝ
  | .inl (), .inl () => 1 | .inl (), .inr (.inl _) => k + 1 / ((n : ℝ) + 1)
  | .inr (.inl (s, _)), .inr (.inl s') => if s = s' then 1 / ((n : ℝ) + 1) - k / (n : ℝ) else 0
  | .inr (.inl (s, t)), .inr (.inr (.inl (s', t'))) =>
      if s = s' then (if t = t' then 1 - k / (n : ℝ) else 0) else 0
  | .inr (.inr s), .inr (.inr (.inr s')) => if s = s' then 1 else 0
  | .inr (.inr s), .inr (.inr (.inl (s', _))) => if s = s' then k / (n : ℝ) else 0 | _, _ => 0
private lemma exists_exA8_mnw_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ y : ExA8Agent n → ExA8Good n → ℝ, (exA8Market n hn).IsMaxNashWelfare y ∧
      (exA8Market n hn).u (.inl ()) (y (.inl ())) < 1 + Real.sqrt n + (n : ℝ) / (n + 1) := by
  let FM := exA8Market n hn; have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  set c : ℝ := (n : ℝ) / ((n : ℝ) + 1); set k_hi : ℝ := min (1 / Real.sqrt (n : ℝ)) c
  set P : ℝ → ℝ := fun k ↦ ((n : ℝ) - k) * (1 + k) + ((n : ℝ) - k) * (1 + (n : ℝ) * k + c) -
    (n : ℝ) * (1 + (n : ℝ) * k + c) * (1 + k)
  have hPk_neg : P k_hi < 0 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rw [show k_hi = 2 / 3 from (min_eq_right ((div_le_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr
        (by norm_num))).mpr (by dsimp [c]; linarith))).trans (by dsimp [c]; norm_num)]
      norm_num [P, c]
    · have hnr3 : (3 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn3)
      have hsq : ((n : ℝ) + 1) ^ 2 < ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnr_pos.le]; nlinarith [sq_nonneg ((n : ℝ) - 3)]
      rw [show k_hi = 1 / Real.sqrt (n : ℝ) from min_eq_left ((div_le_div_iff₀ hsqrt_pos
        (by positivity)).mpr (by nlinarith [mul_pos hnr_pos hsqrt_pos]))]
      set k : ℝ := 1 / Real.sqrt (n : ℝ)
      have hnk2 : (n : ℝ) * k ^ 2 = 1 := by simp [k, Real.sq_sqrt hnr_pos.le, hnr_pos.ne']
      rw [show P k = -1 - 2 * k - k ^ 2 - ((n : ℝ) + 1) * k * c by
        dsimp [P]; linear_combination -(1 + (n : ℝ)) * hnk2]
      nlinarith [(by positivity : 0 < k), (by positivity : 0 < c), sq_nonneg k]
  obtain ⟨k, ⟨hk_pos, hk_lt⟩, hPk0⟩ := intermediate_value_Ioo' (lt_min (by positivity)
    (by positivity)).le (by fun_prop : Continuous P).continuousOn ⟨hPk_neg, by simp [P, hnr_pos]⟩
  have hkn1 : k / (n : ℝ) < 1 / ((n : ℝ) + 1) := (div_lt_div_of_pos_right
    (hk_lt.trans_le (min_le_right _ _)) hnr_pos).trans_eq (by dsimp [c]; field_simp)
  have hknr_lt1 : k / (n : ℝ) < 1 := hkn1.trans ((div_lt_one (by positivity)).mpr (by linarith))
  let y := exA8Param n k; set UA : ℝ := 1 + (n : ℝ) * k + c; set UB : ℝ := 1 - k / n
  set UC := 1 + k; have ⟨hUA_pos, hUC_pos, hUB_pos⟩ : 0 < UA ∧ 0 < UC ∧ 0 < UB :=
    ⟨by positivity, by positivity, sub_pos.mpr hknr_lt1⟩
  have htheta : UB / UA + UB / UC = 1 := by
    dsimp only [UB]; field_simp; dsimp [P, UA, UC] at hPk0 ⊢; linear_combination hPk0
  let q : ExA8Good n → ℝ := fun | .inl () | .inr (.inl _) => 1 / UA | .inr (.inr _) => 1 / UC
  have hq_nn : q ∈ nonnegOrthant (ExA8Good n) :=
    fun j ↦ by rcases j with ⟨⟨⟩⟩ | ⟨_ | _⟩ <;> dsimp [q] <;> positivity
  have hy_nn (i) : y i ∈ nonnegOrthant (ExA8Good n) := fun j ↦ by
    rcases i with ⟨⟨⟩⟩ | ⟨⟨s, t⟩ | s⟩ <;> rcases j with ⟨⟨⟩⟩ | ⟨_ | ⟨⟨_, _⟩ | _⟩⟩ <;>
      dsimp [y, exA8Param] <;> (try split_ifs) <;> linarith [hk_pos, hkn1, hknr_lt1,
        div_pos hk_pos hnr_pos, (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
  have hy_sum (j) : ∑ i, y i j = 1 := by
    rw [exA8_sum_agent]; rcases j with ⟨⟨⟩⟩ | ⟨s | ⟨⟨s, t⟩ | s⟩⟩ <;> simp [y, exA8Param]
    field_simp; ring
  have huA_y : FM.u (.inl ()) (y (.inl ())) = UA := by
    have hA1 : k + 1 / ((n : ℝ) + 1) ≤ 1 := by linarith [hk_lt.trans_le (min_le_right _ _),
      (by dsimp [c]; field_simp : c + 1 / ((n : ℝ) + 1) = 1)]
    simp only [FM, exA8Market, exA8Util_inl, y, exA8Param, min_self, min_eq_left hA1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, UA, c]; field_simp; ring
  have hy_dem (i) : y i ∈ galeDemandSet (FM.u i) q (FM.b i) := by
    rcases i with ⟨⟨⟩⟩ | ⟨⟨s, t⟩ | s⟩
    · exact bool_min_one_gale (exA8PA n) (exA8Util_eq_PA n) hq_nn (hy_nn _) huA_y hUA_pos
        (by rw [dotProduct, exA8_sum_good]; simp [q, y, exA8Param, UA, c]; field_simp; ring)
        fun j hj ↦ by rcases j with ⟨⟨⟩⟩ | ⟨_ | _⟩ <;>
          simp [exA8PA, q, mul_inv_cancel₀ hUA_pos.ne'] at hj ⊢
    · refine gale_slack zero_lt_one (hy_nn _) (by
        simp only [FM, exA8Market, exA8Util_inr_inl, y, exA8Param, ↓reduceIte,
          (by dsimp [UB]; field_simp; ring : 1 / ((n : ℝ) + 1) - k / (n : ℝ) +
          (n : ℝ) / ((n : ℝ) + 1) = UB)]; exact min_self _) hUB_pos fun z hz ↦ ?_
      let g1 : ExA8Good n := .inr (.inl s); let g2 : ExA8Good n := .inr (.inr (.inl (s, t)))
      have hqz : z g1 / UA + z g2 / UC ≤ q ⬝ᵥ z := by
        simpa [q, g1, g2, div_eq_inv_mul, dotProduct, Finset.sum_pair (by simp : g1 ≠ g2)] using
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {g1, g2})
            fun j _ _ ↦ mul_nonneg (hq_nn j) (hz j)
      have hM : min (z g1 + c) (z g2) ≤ (UB / UA) * (z g1 + c) + (UB / UC) * z g2 := by
        linarith [show (UB / UA) * min (z g1 + c) (z g2) + (UB / UC) * min (z g1 + c) (z g2) =
            min (z g1 + c) (z g2) by rw [← add_mul, htheta, one_mul],
          mul_le_mul_of_nonneg_left (min_le_left (z g1 + c) (z g2)) (div_pos hUB_pos hUA_pos).le,
          mul_le_mul_of_nonneg_left (min_le_right (z g1 + c) (z g2)) (div_pos hUB_pos hUC_pos).le]
      have hlin : (UB / UA) * (z g1 + c) + (UB / UC) * z g2 - UB =
          UB * ((z g1 / UA + z g2 / UC) - q ⬝ᵥ y (.inr (.inl (s, t)))) := by
        rw [show q ⬝ᵥ y (.inr (.inl (s, t))) = (1 / ((n : ℝ) + 1) - k / (n : ℝ)) / UA + UB / UC
          by rw [dotProduct, exA8_sum_good]; simp [q, y, exA8Param, UB, div_eq_inv_mul]]
        linear_combination (UB / UA) * (by dsimp [c, UB]; field_simp; ring :
          c = UB - (1 / ((n : ℝ) + 1) - k / (n : ℝ))) + UB * htheta
      simp only [FM, exA8Market, exA8Util_inr_inl, one_mul]
      linarith [hM, mul_le_mul_of_nonneg_left hqz hUB_pos.le, hlin]
    · exact bool_min_one_gale (exA8PC n s) (exA8Util_eq_PC n s) hq_nn (hy_nn _)
        (by simp [FM, exA8Market, exA8Util_inr_inr, y, exA8Param, min_eq_left hknr_lt1.le,
          mul_div_cancel₀ _ hnr_pos.ne', UC]) hUC_pos
        (by rw [dotProduct, exA8_sum_good]; simp [q, y, exA8Param, UC]; field_simp; ring)
        fun j hj ↦ by rcases j with ⟨⟨⟩⟩ | ⟨_ | _⟩ <;>
          simp [exA8PC, q, mul_inv_cancel₀ hUC_pos.ne'] at hj ⊢
  exact ⟨y, mnw_of_gale hy_nn hy_sum hq_nn hy_dem, by
    rw [huA_y]; dsimp [UA, c]; linarith [(mul_lt_mul_of_pos_left (hk_lt.trans_le
      (min_le_left _ _)) hnr_pos).trans_eq (by
      rw [mul_one_div, div_eq_iff hsqrt_pos.ne', ← sq, Real.sq_sqrt hnr_pos.le])]⟩
/-- Every MNW allocation of `exA8Market n hn` gives the Type-A agent `< 1 + √n + n / (n + 1)`. -/
theorem exA8Market_mnw_utility_lt {n : ℕ} (hn : 2 ≤ n) {y : ExA8Agent n → ExA8Good n → ℝ}
    (hy : (exA8Market n hn).IsMaxNashWelfare y) : (exA8Market n hn).u (.inl ()) (y (.inl ())) <
      1 + Real.sqrt (n : ℝ) + (n : ℝ) / ((n : ℝ) + 1) :=
  let ⟨_, hy₀, hlt⟩ := exists_exA8_mnw_witness hn
  (eq_utility_of_isMaxNashWelfare hy hy₀ (.inl ())).trans_lt hlt
/-- Thrifty CE vs MNW gap for `exA8Market`: thrifty CE gives `n + 1`, MNW `< 1 + √n + n/(n+1)`. -/
theorem exA8_nonGale_thriftyCE_mnw_gap {n : ℕ} (hn : 2 ≤ n) :
    (exA8Market n hn).IsThriftyCompetitiveEquilibrium (exA8CEAlloc n) (exA8CEPrice n) ∧
    (exA8Market n hn).u (.inl ()) (exA8CEAlloc n (.inl ())) = (n : ℝ) + 1 ∧
    (∃ y, (exA8Market n hn).IsMaxNashWelfare y) ∧ ∀ y, (exA8Market n hn).IsMaxNashWelfare y →
      (exA8Market n hn).u (.inl ()) (y (.inl ())) < 1 + Real.sqrt n + (n : ℝ) / (n + 1) :=
  ⟨(exA8Market_isThriftyCompetitiveEquilibrium hn).1, (exA8Market_isThriftyCompetitiveEquilibrium
    hn).2, (exists_exA8_mnw_witness hn).elim fun y₀ hy₀ ↦ ⟨y₀, hy₀.1⟩,
    fun _ ↦ exA8Market_mnw_utility_lt hn⟩
/-- At `n = 9`, `k = 9^(-1/2) = 1/3`, `(n + 1) * k / (1 + k - k / n - k^2 / n) = 135 / 52 < 3`. -/
theorem exA8_footnote_intermediate_counterexample : let n : ℝ := 9
    let k : ℝ := (9 : ℝ) ^ (-(1 / 2 : ℝ))
    k = 1 / 3 ∧ (n + 1) * k / (1 + k - k / n - k ^ 2 / n) = 135 / 52 ∧
      ¬ ((n + 1) * k / (1 + k - k / n - k ^ 2 / n) ≥ n * k) ∧
      n / (1 + n * k + n / (n + 1)) + n / (1 + k) ≤ n / (1 - k / n) := by
  have hk : (9 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨hk, ?_, ?_, ?_⟩ <;> (rw [hk]; norm_num)
/-! ### 3. Tightness of the factor-`1/2` bound -/
/-- Tight factor-`1/2` `n`-agent, `n`-good bounded-linear Fisher market (`v_{0, 0} = 1`, unit caps).
-/
def exA9Market (n : ℕ) (hn : 2 ≤ n) : FisherMarket (Fin n) (Fin n) where
  u i x := ∑ j : Fin n, if (i.val == 0) || (j.val != 0) then min (x j) 1 else 0; b _ := 1
  u_util _ := isUtilityFun_sum_bool_min_one _ ⟨⟨1, by omega⟩, by simp⟩; b_pos _ := zero_lt_one
/-- Competitive equilibrium allocation of `exA9Market n hn`. -/
noncomputable def exA9CEAlloc (n : ℕ) (i j : Fin n) : ℝ :=
  if i.val = 0 then if j.val = 0 then 1 else if j.val = 1 then ((n : ℝ) - 1) / (n : ℝ) else 0
  else if j.val = 0 then 0 else if j.val = 1 then 1 / ((n : ℝ) * (n - 1)) else 1 / (n - 1)
/-- Competitive equilibrium price vector of `exA9Market n hn`. -/
noncomputable def exA9CEPrice (n : ℕ) (j : Fin n) : ℝ :=
  if j.val = 0 then 0 else (n : ℝ) / (n - 1)
/-- Diagonal unit allocation maximizing Nash welfare in `exA9Market n hn`. -/
def exA9MNWAlloc (n : ℕ) (i j : Fin n) : ℝ := if i = j then 1 else 0
/-- Tightness of the `1/2` bound: CE gives `1 + (n - 1)/n → 2`, MNW gives `1` (`ratio → 1/2`). -/
theorem exA9_tight_main_result : (∀ {n : ℕ} (hn : 2 ≤ n),
      (exA9Market n hn).IsCompetitiveEquilibrium (exA9CEAlloc n) (exA9CEPrice n) ∧
      (exA9Market n hn).u ⟨0, by omega⟩ (exA9CEAlloc n ⟨0, by omega⟩) =
        1 + ((n : ℝ) - 1) / (n : ℝ) ∧ (exA9Market n hn).IsMaxNashWelfare (exA9MNWAlloc n) ∧
      (∀ y, (exA9Market n hn).IsMaxNashWelfare y → (∀ i, (exA9Market n hn).u i (y i) = 1) ∧
        (exA9Market n hn).u ⟨0, by omega⟩ (y ⟨0, by omega⟩) / (exA9Market n hn).u ⟨0, by omega⟩
          (exA9CEAlloc n ⟨0, by omega⟩) = 1 / (2 - 1 / (n : ℝ)))) ∧
    Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ ↦ 1 / (2 - 1 / (n : ℝ))) atTop (𝓝 (1 / 2)) := by
  have hsub : Tendsto (fun n : ℕ ↦ (2 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  refine ⟨fun {n} hn ↦ ?_, hsub.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp; ring),
    tendsto_const_nhds.div hsub (by norm_num)⟩
  let FM := exA9Market n hn; have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn)
  have ⟨hn_pos, hn1_pos⟩ : (0 : ℝ) < (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) - 1 := ⟨by linarith, by linarith⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hp_dot (z : Fin n → ℝ) : exA9CEPrice n ⬝ᵥ z =
      ((n : ℝ) / ((n : ℝ) - 1)) * ∑ j : Fin n, if j.val = 0 then 0 else z j := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj0 : j.val = 0 <;> simp [exA9CEPrice, hj0]
  have hsum_off0 (i : Fin n) : ∑ j : Fin n, (if j.val = 0 then 0 else exA9CEAlloc n i j) =
      ((n : ℝ) - 1) / (n : ℝ) := by
    rcases n with _ | _ | m <;> try omega
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun (k : Fin m) _ ↦ show
        (if k.succ.succ.val = 0 then 0 else exA9CEAlloc (m + 2) i k.succ.succ) =
          if i.val = 0 then 0 else 1 / ((m : ℝ) + 1) from by
            simp [exA9CEAlloc]; split_ifs <;> ring]
    by_cases hi0 : i.val = 0 <;> simp [exA9CEAlloc, hi0]; field_simp; ring
  have h1_sum (c : ℝ) : ∑ j : Fin n, (if j.val = 0 then c else 0) = c := by
    rw [sum_fin_const_off1 hn _ 0 fun j hj ↦ by simp [hj]]; simp
  have hui_ce (i : Fin n) : FM.u i (exA9CEAlloc n i) = (if i.val = 0 then 1 else 0) +
      ((n : ℝ) - 1) / (n : ℝ) := by
    rw [← hsum_off0 i, ← h1_sum (if i.val = 0 then 1 else 0), ← Finset.sum_add_distrib]
    have hle1 (j : Fin n) : exA9CEAlloc n i j ≤ 1 := by dsimp [exA9CEAlloc]; split_ifs <;> first
      | exact le_rfl | exact zero_le_one | exact (div_le_one (by positivity)).mpr (by nlinarith)
    simp only [FM, exA9Market, min_eq_left (hle1 _)]; exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hj0 : j.val = 0 <;> by_cases hi0 : i.val = 0 <;> simp [hj0, hi0, exA9CEAlloc]
  have hclear_ce (j : Fin n) : ∑ i : Fin n, exA9CEAlloc n i j = 1 := by
    rw [sum_fin_const_off1 hn _ (if j.val = 0 then 0 else if j.val = 1 then
      1 / ((n : ℝ) * ((n : ℝ) - 1)) else 1 / ((n : ℝ) - 1)) fun i h ↦ by simp [exA9CEAlloc, h]]
    by_cases hj0 : j.val = 0; · simp [exA9CEAlloc, hj0]
    · by_cases hj1 : j.val = 1 <;> simp only [exA9CEAlloc, hj0, hj1, ↓reduceIte, one_ne_zero] <;>
        (field_simp; ring)
  have hu_mnw_one (i) : FM.u i (exA9MNWAlloc n i) = 1 := by
    simp only [FM, exA9Market, exA9MNWAlloc]; rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      simp [Ne.symm hji]) (by simp)]; by_cases hi0 : i.val = 0 <;> simp [hi0]
  have hmnw : FM.IsMaxNashWelfare (exA9MNWAlloc n) :=
    mnw_of_gale (fun i j ↦ by dsimp [exA9MNWAlloc]; split_ifs <;> norm_num)
      (fun j ↦ by simp [exA9MNWAlloc]) (q := fun _ ↦ 1) (fun _ ↦ zero_le_one) fun i ↦
        bool_min_one_gale _ (fun _ ↦ rfl) (fun _ ↦ zero_le_one)
          (fun j ↦ by dsimp [exA9MNWAlloc]; split_ifs <;> norm_num) (hu_mnw_one i) zero_lt_one
          (by simp [dotProduct, exA9MNWAlloc]) fun _ _ ↦ by norm_num
  refine ⟨⟨fun j ↦ by dsimp [exA9CEPrice]; split_ifs <;> positivity, fun i ↦ ⟨fun j ↦ by
    dsimp [exA9CEAlloc]; split_ifs <;> positivity,
    by rw [hp_dot, hsum_off0 i]; dsimp [FM, exA9Market]; exact le_of_eq (by field_simp),
    fun z _ hz_b ↦ by
      have hz0 : ∑ j : Fin n, (if j.val = 0 then 0 else z j) ≤ ((n : ℝ) - 1) / n := by
        simpa [FM, exA9Market] using (le_div_iff₀' (div_pos hn_pos hn1_pos)).mpr
          ((hp_dot z).symm.trans_le hz_b)
      rw [hui_ce i, ← h1_sum (if i.val = 0 then 1 else 0)]
      refine le_trans ?_ (add_le_add_right hz0 _); rw [← Finset.sum_add_distrib]
      simp only [exA9Market]; exact Finset.sum_le_sum fun j _ ↦ by
        by_cases hj0 : j.val = 0 <;> by_cases hi0 : i.val = 0 <;> simp [hj0, hi0]⟩,
    fun j ↦ (hclear_ce j).le, fun j _ ↦ hclear_ce j⟩, by simpa [j₀] using hui_ce j₀, hmnw,
    fun y hy ↦ ⟨fun i ↦ (eq_utility_of_isMaxNashWelfare hy hmnw i).trans (hu_mnw_one i), by
      rw [(eq_utility_of_isMaxNashWelfare hy hmnw j₀).trans (hu_mnw_one j₀), show
        FM.u j₀ (exA9CEAlloc n j₀) = 1 + ((n : ℝ) - 1) / n by simpa [j₀] using hui_ce j₀]
      congr 1; field_simp; ring⟩⟩
/-! ### 4. Satiable Leontief-free utilities: `(Σ)` failure and CE vs MNW gap -/
/-- Literal `x ↦ max (x 0 + x 1) 1` on `Fin 2 → ℝ` fails `u 0 = 0` and concavity. -/
theorem sec2Remark_max_not_isUtilityFun : (fun x : Fin 2 → ℝ ↦ max (x 0 + x 1) 1) 0 = 1 ∧
    ¬ ConcaveOn ℝ (nonnegOrthant (Fin 2)) (fun x : Fin 2 → ℝ ↦ max (x 0 + x 1) 1) ∧
    ¬ IsUtilityFun (fun x : Fin 2 → ℝ ↦ max (x 0 + x 1) 1) := by
  refine ⟨by norm_num, fun hc ↦ ?_, fun hu ↦ by have h0 := hu.map_zero; norm_num at h0⟩
  have h := hc.2 (zero_mem_nonnegOrthant _)
    (fun j ↦ by fin_cases j <;> norm_num : (![2, 0] : Fin 2 → ℝ) ∈ nonnegOrthant _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (0 : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![2, 0] : Fin 2 → ℝ) = ![1, 0] by
    ext j; fin_cases j <;> norm_num] at h; norm_num at h
/-- Satiable two-good Leontief-free utility `u(x) = min (x 0 + x 1) 1`. -/
def sec2RemarkUtil (x : Fin 2 → ℝ) : ℝ := min (x 0 + x 1) 1
theorem sec2RemarkUtil_def : sec2RemarkUtil = fun x : Fin 2 → ℝ ↦ min (x 0 + x 1) 1 := rfl
@[simp, grind =]
theorem sec2RemarkUtil_apply (x : Fin 2 → ℝ) : sec2RemarkUtil x = min (x 0 + x 1) 1 := rfl
/-- `sec2RemarkUtil` is a generalized network utility violating `IsSigmaGaleSubstitutes`. -/
theorem sec2Remark_min_not_isSigmaGaleSubstitutes : IsGeneralizedNetworkUtility sec2RemarkUtil ∧
    IsUtilityFun sec2RemarkUtil ∧ (0 : Fin 2 → ℝ) ∈ galePriceDomain sec2RemarkUtil ∧
    (![1, 0] : Fin 2 → ℝ) ∈ galeDemandSet sec2RemarkUtil 0 1 ∧
    galeDemandSet sec2RemarkUtil ![2, 1] 1 = {(![0, 1] : Fin 2 → ℝ)} ∧
    ¬ IsSigmaGaleSubstitutes sec2RemarkUtil := by
  have hgn : IsGeneralizedNetworkUtility sec2RemarkUtil := (cappedSum_isGeneralizedNetworkUtility
    ⟨0⟩ zero_lt_one).of_eq_on fun _ _ ↦ by simp [Fin.sum_univ_two]
  have h0d := (galePriceDomain_eq_nonnegOrthant_of_isGeneralizedNetworkUtility hgn).symm ▸
    zero_mem_nonnegOrthant _
  have hy0 : (![1, 0] : Fin 2 → ℝ) ∈ galeDemandSet sec2RemarkUtil 0 1 := gale_slack zero_lt_one
    (fun j ↦ by fin_cases j <;> norm_num) (by norm_num) zero_lt_one fun _ _ ↦ by simp
  have hq : galeDemandSet sec2RemarkUtil ![2, 1] 1 = {(![0, 1] : Fin 2 → ℝ)} := gale_singleton
    zero_lt_one (fun j ↦ by fin_cases j <;> norm_num) (by norm_num) zero_lt_one (fun z hz ↦ by
      simp only [sec2RemarkUtil_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]; linarith [hz 0, min_le_left (z 0 + z 1) 1])
    fun z hz hu hqp ↦ by
      simp only [sec2RemarkUtil_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hu hqp
      ext j; fin_cases j <;> simp <;> linarith [hz 0, min_le_left (z 0 + z 1) 1]
  refine ⟨hgn, isUtilityFun_of_isGeneralizedNetworkUtility hgn, h0d, hy0, hq, fun hsig ↦ ?_⟩
  obtain ⟨y', hm, hl⟩ := hsig.2 h0d 1 zero_lt_one ![2, 1] (fun j ↦ by fin_cases j <;> norm_num)
    ![1, 0] hy0; have h1 := hl 1; rw [hq, Set.mem_singleton_iff] at hm; rw [hm] at h1
  norm_num at h1
/-- Fisher market with `n + 1` agents, `n` goods, and satiable Leontief-free agent `n`. -/
def exA10Market (n : ℕ) (hn : 2 ≤ n) (ε B : ℝ) (hε1 : ε < 1) (hB : 0 < B) :
    FisherMarket (Fin (n + 1)) (Fin n) where
  u i x := if h : i.val < n then x ⟨i.val, h⟩ else min (∑ j, x j) (((n : ℝ) - 1) * (1 - ε))
  b i := if i.val < n then 1 else B; b_pos i := by by_cases h : i.val < n <;> simp [h, hB]
  u_util i := by
    by_cases h : i.val < n <;> simp only [h, ↓reduceDIte]
    · rw [show (fun x : Fin n → ℝ ↦ x ⟨i.val, h⟩) = linearUtility (fun j : Fin n ↦
        if j = ⟨i.val, h⟩ then 1 else 0) by ext x; simp [linearUtility_apply, dotProduct]]
      exact isUtilityFun_linearUtility (fun j ↦ by split_ifs <;> norm_num) ⟨⟨i.val, h⟩, by simp⟩
    · have : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn)
      exact isUtilityFun_of_isGeneralizedNetworkUtility
        (cappedSum_isGeneralizedNetworkUtility ⟨⟨0, by omega⟩⟩ (by nlinarith))
/-- Non-thrifty competitive equilibrium allocation of `exA10Market`. -/
noncomputable def exA10CEAlloc (n : ℕ) (ε : ℝ) (i : Fin (n + 1)) (j : Fin n) : ℝ :=
  if i.val < n then if i.val = j.val then (if i.val = 0 then 1 else ε) else 0
  else if j.val = 0 then 0 else 1 - ε
/-- Non-thrifty competitive equilibrium price vector of `exA10Market`. -/
noncomputable def exA10CEPrice (n : ℕ) (ε : ℝ) (j : Fin n) : ℝ := if j.val = 0 then 1 else 1 / ε
/-- Symmetric parametric maximum Nash welfare allocation of `exA10Market`. -/
noncomputable def exA10MNWAlloc (n : ℕ) (ε : ℝ) (i : Fin (n + 1)) (j : Fin n) : ℝ :=
  if i.val < n then if i.val = j.val then ε + (1 - ε) / (n : ℝ) else 0
  else (1 - ε) * ((n : ℝ) - 1) / (n : ℝ)
/-- `(Σ)` failure, exact parametric MNW formula, and `< 1/2` CE gap for `exA10Market`. -/
theorem exA10_leontiefFree_violates_sigma_and_ce_bound :
    (∀ {n : ℕ} (hn : 2 ≤ n) {ε B : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
        (hB : ((n : ℝ) - 1) * (1 - ε) / ε < B),
      let hB0 : 0 < B := (div_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hn : (1 : ℝ) < n))
        (sub_pos.mpr hε1)) hε0).trans hB; let FM := exA10Market n hn ε B hε1 hB0
      FM.IsCompetitiveEquilibrium (exA10CEAlloc n ε) (exA10CEPrice n ε) ∧
      FM.u 0 (exA10CEAlloc n ε 0) = 1 ∧ IsGeneralizedNetworkUtility (FM.u (Fin.last n)) ∧
      exA10CEAlloc n ε (Fin.last n) ∈ galeDemandSet (FM.u (Fin.last n)) 0 B ∧
      exA10CEAlloc n ε (Fin.last n) ⟨0, by omega⟩ = 0 ∧
      (∀ y' ∈ galeDemandSet (FM.u (Fin.last n)) (exA10CEPrice n ε) B, 0 < y' ⟨0, by omega⟩) ∧
      ¬ IsSigmaGaleSubstitutes (FM.u (Fin.last n)) ∧
      FM.IsMaxNashWelfare (exA10MNWAlloc n ε) ∧
      (∀ y, FM.IsMaxNashWelfare y → FM.u 0 (y 0) = ε + (1 - ε) / (n : ℝ)) ∧
      (3 ≤ n → ε < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) →
        ∀ y, FM.IsMaxNashWelfare y → FM.u 0 (y 0) < (1 / 2) * FM.u 0 (exA10CEAlloc n ε 0))) ∧
    (let FM := exA10Market 3 (by decide) (1 / 10) 100 (by norm_num) (by norm_num)
     let y_mnw : Fin 4 → Fin 3 → ℝ :=
       ![![2 / 5, 0, 0], ![0, 2 / 5, 0], ![0, 0, 2 / 5], ![3 / 5, 3 / 5, 3 / 5]]
     FM.IsMaxNashWelfare y_mnw ∧ ∀ y, FM.IsMaxNashWelfare y →
       FM.u 0 (y 0) = 2 / 5 ∧ FM.u 0 (y 0) < (1 / 2) * FM.u 0 (exA10CEAlloc 3 (1 / 10) 0)) := by
  have hparam : ∀ {n : ℕ} (hn : 2 ≤ n) {ε B : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
      (hB : ((n : ℝ) - 1) * (1 - ε) / ε < B),
      let hB0 : 0 < B := (div_pos (mul_pos (sub_pos.mpr (by exact_mod_cast hn : (1 : ℝ) < n))
        (sub_pos.mpr hε1)) hε0).trans hB; let FM := exA10Market n hn ε B hε1 hB0
      FM.IsCompetitiveEquilibrium (exA10CEAlloc n ε) (exA10CEPrice n ε) ∧
      FM.u 0 (exA10CEAlloc n ε 0) = 1 ∧ IsGeneralizedNetworkUtility (FM.u (Fin.last n)) ∧
      exA10CEAlloc n ε (Fin.last n) ∈ galeDemandSet (FM.u (Fin.last n)) 0 B ∧
      exA10CEAlloc n ε (Fin.last n) ⟨0, by omega⟩ = 0 ∧
      (∀ y' ∈ galeDemandSet (FM.u (Fin.last n)) (exA10CEPrice n ε) B, 0 < y' ⟨0, by omega⟩) ∧
      ¬ IsSigmaGaleSubstitutes (FM.u (Fin.last n)) ∧
      FM.IsMaxNashWelfare (exA10MNWAlloc n ε) ∧
      (∀ y, FM.IsMaxNashWelfare y → FM.u 0 (y 0) = ε + (1 - ε) / (n : ℝ)) ∧
      (3 ≤ n → ε < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) →
        ∀ y, FM.IsMaxNashWelfare y → FM.u 0 (y 0) < (1 / 2) * FM.u 0 (exA10CEAlloc n ε 0)) := by
    intro n hn ε B hε0 hε1 hB
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); have hn0 : 0 < n := (by omega)
    set C : ℝ := ((n : ℝ) - 1) * (1 - ε); have hC : 0 < C := by dsimp [C]; nlinarith
    have hB0 : 0 < B := (div_pos hC hε0).trans hB
    let FM := exA10Market n hn ε B hε1 hB0; let j₀ : Fin n := ⟨0, by omega⟩
    have hpn : exA10CEPrice n ε ∈ nonnegOrthant (Fin n) :=
      fun j ↦ by dsimp [exA10CEPrice]; split_ifs <;> positivity
    have hdot0 {w : Fin n → ℝ} (hw0 : w j₀ = 0) : exA10CEPrice n ε ⬝ᵥ w = (1 / ε) * ∑ j, w j := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
        by_cases hj : j = j₀; · subst hj; simp [exA10CEPrice, j₀, hw0]
        · simp [exA10CEPrice, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
    have hsl : ∑ j : Fin n, exA10CEAlloc n ε (Fin.last n) j = C := by
      rw [sum_fin_const_off1 hn _ (1 - ε) fun j hj ↦ by simp [exA10CEAlloc, hj]]
      simp [exA10CEAlloc, C]
    have hcl (j : Fin n) : ∑ i : Fin (n + 1), exA10CEAlloc n ε i j = 1 := by
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_single j (fun i _ hij ↦ by
        simp [exA10CEAlloc, i.isLt, Fin.val_ne_of_ne hij]) (by simp)]
      by_cases hj : j.val = 0 <;> simp [exA10CEAlloc, j.isLt, hj, show n ≠ 0 by omega]
    have hce : FM.IsCompetitiveEquilibrium (exA10CEAlloc n ε) (exA10CEPrice n ε) :=
      ⟨hpn, fun i ↦ by
        have hxn : exA10CEAlloc n ε i ∈ nonnegOrthant (Fin n) :=
          fun j ↦ by dsimp [exA10CEAlloc]; split_ifs <;> linarith
        by_cases hi : i.val < n
        · let ji : Fin n := ⟨i.val, hi⟩; refine ⟨hxn, ?_, fun z hzn hzb ↦ ?_⟩
          · simp only [FM, exA10Market, hi, ↓reduceIte, dotProduct]; rw [Finset.sum_eq_single ji
              (fun j _ hji ↦ by simp [exA10CEAlloc, hi,
                show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]) (by simp)]
            by_cases h0 : i.val = 0 <;> simp [exA10CEPrice, exA10CEAlloc, hi, h0, ji, hn0,
              inv_mul_cancel₀ hε0.ne']
          · simp only [FM, exA10Market, hi, ↓reduceDIte, ↓reduceIte] at hzb ⊢
            have h1 := (Finset.single_le_sum (fun m _ ↦ mul_nonneg (hpn m) (hzn m))
              (Finset.mem_univ ji)).trans hzb; by_cases h0 : i.val = 0
            · simp only [exA10CEAlloc, exA10CEPrice, ji, h0, hn0, ↓reduceIte] at h1 ⊢; linarith
            · simp only [exA10CEAlloc, exA10CEPrice, hi, ji, h0, ↓reduceIte] at h1 ⊢
              nlinarith [mul_inv_cancel₀ hε0.ne', show 1 / ε * z ji * ε = z ji by field_simp]
        · rw [show i = Fin.last n from Fin.ext (by linarith [i.isLt])] at hxn ⊢
          refine ⟨hxn, ?_, fun z _ _ ↦ by simp [FM, exA10Market, hsl, C]⟩
          simp only [FM, exA10Market, Fin.val_last, lt_self_iff_false, ↓reduceIte]
          rw [hdot0 (by simp [exA10CEAlloc, j₀]), hsl, one_div_mul_eq_div]; exact hB.le,
        fun j ↦ (hcl j).le, fun j _ ↦ hcl j⟩
    have hgn : IsGeneralizedNetworkUtility (FM.u (Fin.last n)) :=
      by simpa [FM, exA10Market] using cappedSum_isGeneralizedNetworkUtility ⟨j₀⟩ hC
    have hd0 : exA10CEAlloc n ε (Fin.last n) ∈ galeDemandSet (FM.u (Fin.last n)) 0 B :=
      gale_slack hB0 (hce.2.1 (Fin.last n)).1 (by simp [FM, exA10Market, hsl, C]) hC
        fun z _ ↦ by simpa [FM, exA10Market] using
          mul_nonpos_of_nonneg_of_nonpos hB0.le (sub_nonpos.mpr (min_le_right _ C))
    have hpos0 (y') (hy' : y' ∈ galeDemandSet (FM.u (Fin.last n)) (exA10CEPrice n ε) B) :
        0 < y' j₀ := by
      rcases mem_galeDemandSet_iff.mp hy' with ⟨hyn, hyp, hym⟩; by_contra hle0
      have hy0 : y' j₀ = 0 := le_antisymm (not_lt.mp hle0) (hyn j₀); set S : ℝ := ∑ j, y' j
      have hSp : 0 < S := by simp only [FM, exA10Market, Fin.val_last, lt_self_iff_false,
        ↓reduceDIte] at hyp; exact hyp.trans_le (min_le_left _ _)
      let z : Fin n → ℝ := fun j ↦ if j = j₀ then S else 0
      have huz : FM.u (Fin.last n) z = FM.u (Fin.last n) y' := by simp [FM, exA10Market, z, S]
      refine not_le_of_gt ?_ (hym z (fun j ↦ by dsimp [z]; split_ifs <;> positivity) (huz ▸ hyp))
      simp only [galeObj_def, huz, show exA10CEPrice n ε ⬝ᵥ z = S by
        simp [dotProduct, z, exA10CEPrice, j₀], hdot0 hy0, ← show S = ∑ j, y' j from rfl]
      linarith [lt_mul_of_one_lt_left hSp ((one_lt_div hε0).mpr hε1)]
    have hnsig : ¬ IsSigmaGaleSubstitutes (FM.u (Fin.last n)) := fun hs ↦ by
      obtain ⟨y', hd, hl⟩ := hs.2 ((galePriceDomain_eq_nonnegOrthant_of_isGeneralizedNetworkUtility
        hgn).symm ▸ zero_mem_nonnegOrthant _) B hB0 _ hpn _ hd0
      have := hpos0 y' hd; have hle := hl j₀; simp [exA10CEAlloc, j₀] at hle; linarith
    set U : ℝ := ε + (1 - ε) / (n : ℝ)
    have hU : 0 < U := by dsimp [U]; positivity
    let q : Fin n → ℝ := fun _ ↦ 1 / U
    have hq_nn : q ∈ nonnegOrthant (Fin n) := fun _ ↦ div_nonneg zero_le_one hU.le
    have hmn_nn (i : Fin (n + 1)) : exA10MNWAlloc n ε i ∈ nonnegOrthant (Fin n) := fun j ↦ by
      dsimp [exA10MNWAlloc]; split_ifs
      · exact hU.le
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) (by linarith)) (by linarith)
    have hmn_sum (j : Fin n) : ∑ i : Fin (n + 1), exA10MNWAlloc n ε i j = 1 := by
      rw [Fin.sum_univ_castSucc, Finset.sum_eq_single j (fun i _ hij ↦ by
        simp [exA10MNWAlloc, i.isLt, Fin.val_ne_of_ne hij]) (by simp)]
      have hne : (n : ℝ) ≠ 0 := by linarith
      simp [exA10MNWAlloc, j.isLt]; field_simp; ring
    have hmn_last : ∑ j : Fin n, exA10MNWAlloc n ε (Fin.last n) j = C := by
      have hne : (n : ℝ) ≠ 0 := by linarith
      simp [exA10MNWAlloc, C]; field_simp
    have hmn_dem (i : Fin (n + 1)) : exA10MNWAlloc n ε i ∈ galeDemandSet (FM.u i) q (FM.b i) := by
      by_cases hi : i.val < n
      · let ji : Fin n := ⟨i.val, hi⟩
        refine gale_slack (by simp [FM, exA10Market, hi]) (hmn_nn i)
          (by simp [FM, exA10Market, exA10MNWAlloc, hi, U]) hU fun z hz ↦ ?_
        have hqz : q ⬝ᵥ z = (1 / U) * ∑ j, z j := by simp [dotProduct, q, Finset.mul_sum]
        have hqy : q ⬝ᵥ exA10MNWAlloc n ε i = 1 := by
          rw [dotProduct, Finset.sum_eq_single ji (fun j _ hji ↦ by
            simp [exA10MNWAlloc, hi, show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)])
            (by simp)]
          simp only [q, exA10MNWAlloc, hi, ↓reduceIte, ji, one_div]
          exact inv_mul_cancel₀ hU.ne'
        have hle : z ji ≤ ∑ j, z j := Finset.single_le_sum (fun j _ ↦ hz j) (Finset.mem_univ ji)
        simp only [FM, exA10Market, hi, ↓reduceDIte, ↓reduceIte, one_mul, hqz, hqy]
        rw [mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel hU.ne', one_mul]
        linarith
      · rw [show i = Fin.last n from Fin.ext (by linarith [i.isLt])]
        refine gale_slack (by simp [FM, exA10Market, hB0]) (hmn_nn _)
          (by simp [FM, exA10Market, hmn_last, C]) hC fun z _ ↦ ?_
        have hεU : ε < U := lt_add_of_pos_right ε (div_pos (sub_pos.mpr hε1) (by linarith))
        have hCU_lt_B : C / U < B := (div_lt_div_of_pos_left hC hε0 hεU).trans hB
        have hqz : q ⬝ᵥ z = (1 / U) * ∑ j, z j := by simp [dotProduct, q, Finset.mul_sum]
        have hqy : q ⬝ᵥ exA10MNWAlloc n ε (Fin.last n) = (1 / U) * C := by
          rw [dotProduct]; simp only [q, ← Finset.mul_sum, hmn_last]
        simp only [FM, exA10Market, Fin.val_last, lt_self_iff_false, ↓reduceDIte, ↓reduceIte,
          hqz, hqy, ← mul_sub]
        rw [← mul_assoc, mul_one_div]
        rcases le_total (∑ j, z j) C with hSC | hCS
        · rw [min_eq_left hSC]; exact mul_le_mul_of_nonpos_right hCU_lt_B.le (sub_nonpos.mpr hSC)
        · rw [min_eq_right hCS, sub_self, mul_zero]
          exact mul_nonneg (div_pos hC hU).le (sub_nonneg.mpr hCS)
    have hmnw : FM.IsMaxNashWelfare (exA10MNWAlloc n ε) :=
      mnw_of_gale hmn_nn hmn_sum hq_nn hmn_dem
    have hu0_mnw : ∀ y, FM.IsMaxNashWelfare y → FM.u 0 (y 0) = U := fun y hy ↦
      (eq_utility_of_isMaxNashWelfare hy hmnw 0).trans (by
        simp [FM, exA10Market, exA10MNWAlloc, hn0, U])
    have hu0_ce : FM.u 0 (exA10CEAlloc n ε 0) = 1 := by simp [FM, exA10Market, exA10CEAlloc, hn0]
    have h_half : 3 ≤ n → ε < ((n : ℝ) - 2) / (2 * ((n : ℝ) - 1)) →
        ∀ y, FM.IsMaxNashWelfare y → FM.u 0 (y 0) < (1 / 2) * FM.u 0 (exA10CEAlloc n ε 0) := by
      intro hn3 hε_half y hy
      rw [hu0_mnw y hy, hu0_ce, mul_one]
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hlt := (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * ((n : ℝ) - 1))).mp hε_half
      rw [← sub_pos, show (1 / 2 : ℝ) - U =
        ((n : ℝ) - 2 - ε * (2 * ((n : ℝ) - 1))) / (2 * (n : ℝ)) by dsimp [U]; field_simp; ring]
      exact div_pos (by linarith) (by linarith)
    exact ⟨hce, hu0_ce, hgn, hd0, by simp [exA10CEAlloc], hpos0, hnsig, hmnw, hu0_mnw, h_half⟩
  refine ⟨hparam, ?_⟩
  rcases hparam (n := 3) (by decide) (ε := 1 / 10) (B := 100) (by norm_num) (by norm_num)
    (by norm_num) with ⟨_, _, _, _, _, _, _, h3mnw, h3u, h3half⟩
  dsimp only
  have hym : (![![2 / 5, 0, 0], ![0, 2 / 5, 0], ![0, 0, 2 / 5], ![3 / 5, 3 / 5, 3 / 5]] :
      Fin 4 → Fin 3 → ℝ) = exA10MNWAlloc 3 (1 / 10) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [exA10MNWAlloc]
  refine ⟨hym ▸ h3mnw, fun y hy ↦ ?_⟩
  have hu := h3u y hy
  norm_num at hu
  exact ⟨hu, h3half (by decide) (by norm_num) y hy⟩
/-! ### 5. Matching utilities violate Gale-substitutes -/
/-- Three-good unit-capacity matching utility with item weights `(1, 5/2, 7/10)`. -/
noncomputable def matchingUtil3 (x : Fin 3 → ℝ) : ℝ := sSup {r : ℝ | ∃ w ∈ nonnegOrthant (Fin 3),
  w ≤ x ∧ w 0 + w 1 + w 2 ≤ 1 ∧ r = w 0 + (5 / 2) * w 1 + (7 / 10) * w 2}
theorem matchingUtil3_def (x : Fin 3 → ℝ) : matchingUtil3 x = sSup {r : ℝ | ∃ w ∈ nonnegOrthant
    (Fin 3), w ≤ x ∧ w 0 + w 1 + w 2 ≤ 1 ∧ r = w 0 + (5 / 2) * w 1 + (7 / 10) * w 2} := rfl
private lemma min_add_sub_min_le {a b : ℝ} (hb : 0 ≤ b) : min (a + b) 1 - min a 1 ≤ b := by
  rcases le_total a 1 with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
    linarith [min_le_left (a + b) 1, min_le_right (a + b) 1]
/-- Closed-form piecewise-linear formula for `matchingUtil3` on the nonnegative orthant. -/
theorem matchingUtil3_eq {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant (Fin 3)) : matchingUtil3 x =
    (3 / 2) * min (x 1) 1 + (3 / 10) * min (x 0 + x 1) 1 +
      (7 / 10) * min (x 0 + x 1 + x 2) 1 := by
  set U := (3 / 2) * min (x 1) 1 + (3 / 10) * min (x 0 + x 1) 1 +
    (7 / 10) * min (x 0 + x 1 + x 2) 1
  have hub : ∀ r ∈ {r : ℝ | ∃ w ∈ nonnegOrthant (Fin 3), w ≤ x ∧ w 0 + w 1 + w 2 ≤ 1 ∧
      r = w 0 + (5 / 2) * w 1 + (7 / 10) * w 2}, r ≤ U := by
    rintro _ ⟨w, hw, hwx, hw1, rfl⟩
    dsimp [U]; linarith [le_min (hwx 1) (by linarith [hw 0, hw 2] : w 1 ≤ 1),
      le_min (add_le_add (hwx 0) (hwx 1)) (by linarith [hw 2] : w 0 + w 1 ≤ 1),
      le_min (add_le_add (add_le_add (hwx 0) (hwx 1)) (hwx 2)) hw1]
  refine le_antisymm (csSup_le ⟨0, 0, zero_mem_nonnegOrthant _, hx, by norm_num, by norm_num⟩ hub)
    (le_csSup ⟨U, hub⟩ ⟨![min (x 0 + x 1) 1 - min (x 1) 1, min (x 1) 1,
      min (x 0 + x 1 + x 2) 1 - min (x 0 + x 1) 1], fun j ↦ by
        fin_cases j <;> dsimp <;> [exact sub_nonneg.mpr (min_le_min_right 1 (by linarith [hx 0]));
          exact le_min (hx 1) zero_le_one;
          exact sub_nonneg.mpr (min_le_min_right 1 (by linarith [hx 2]))],
      fun j ↦ by
        fin_cases j <;> dsimp <;> [exact (add_comm (x 0) (x 1)) ▸ min_add_sub_min_le (hx 0);
          exact min_le_left _ _; exact min_add_sub_min_le (hx 2)],
      by dsimp; linarith [min_le_right (x 0 + x 1 + x 2) 1], by dsimp [U]; ring⟩)
/-- `matchingUtil3` satisfies `IsUtilityFun`. -/
scoped instance instIsUtilityFunMatchingUtil3 : IsUtilityFun matchingUtil3 where
  map_zero := by rw [matchingUtil3_eq (zero_mem_nonnegOrthant _)]; norm_num
  concaveOn := ⟨convex_nonnegOrthant _, fun x hx y hy a b ha hb hab ↦ by
    rw [matchingUtil3_eq hx, matchingUtil3_eq hy, matchingUtil3_eq (convex_nonnegOrthant _ hx hy
      ha hb hab)]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hm (u v : ℝ) : a * min u 1 + b * min v 1 ≤ min (a * u + b * v) 1 :=
      (concave_min_step ha hb).trans_eq (by rw [mul_one, mul_one, hab])
    rw [show a * x 0 + b * y 0 + (a * x 1 + b * y 1) = a * (x 0 + x 1) + b * (y 0 + y 1) by ring,
      show a * (x 0 + x 1) + b * (y 0 + y 1) + (a * x 2 + b * y 2) =
        a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) by ring]
    linarith [hm (x 1) (y 1), hm (x 0 + x 1) (y 0 + y 1), hm (x 0 + x 1 + x 2) (y 0 + y 1 + y 2)]⟩
  continuousOn := (Continuous.continuousOn (show Continuous fun x : Fin 3 → ℝ ↦
    (3 / 2) * min (x 1) 1 + (3 / 10) * min (x 0 + x 1) 1 +
      (7 / 10) * min (x 0 + x 1 + x 2) 1 by fun_prop)).congr fun _ hx ↦ matchingUtil3_eq hx
  monotoneOn x hx y hy hxy := by
    rw [matchingUtil3_eq hx, matchingUtil3_eq hy]
    gcongr <;> [exact hxy 1; exact hxy 0; exact hxy 1; exact hxy 0; exact hxy 1; exact hxy 2]
  exists_pos := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one,
    by rw [matchingUtil3_eq (fun _ ↦ zero_le_one)]; norm_num⟩
/-- `matchingUtil3` satisfies `IsUtilityFun`. -/
theorem isUtilityFun_matchingUtil3 : IsUtilityFun matchingUtil3 := inferInstance
private noncomputable abbrev m3Lin (z : Fin 3 → ℝ) : ℝ :=
  (3 / 2) * min (z 1) 1 + (3 / 10) * min (z 0 + z 1) 1 + (7 / 10) * min (z 0 + z 1 + z 2) 1
private lemma m3_gale_eq (q y : Fin 3 → ℝ) (U : ℝ) (hy : y ∈ nonnegOrthant (Fin 3))
    (huy : m3Lin y = U) (hU : 0 < U)
    (hsl : ∀ z ∈ nonnegOrthant (Fin 3), min (z 1) 1 ≤ z 1 ∧ min (z 0 + z 1) 1 ≤ z 0 + z 1 ∧
      min (z 0 + z 1 + z 2) 1 ≤ z 0 + z 1 + z 2 ∧ min (z 0 + z 1 + z 2) 1 ≤ 1 →
        m3Lin z - U ≤ U * (q ⬝ᵥ z - q ⬝ᵥ y))
    (heq : ∀ z ∈ nonnegOrthant (Fin 3), min (z 1) 1 ≤ z 1 ∧ min (z 0 + z 1) 1 ≤ z 0 + z 1 ∧
      min (z 0 + z 1 + z 2) 1 ≤ z 0 + z 1 + z 2 ∧ min (z 0 + z 1 + z 2) 1 ≤ 1 →
        m3Lin z = U → q ⬝ᵥ z ≤ q ⬝ᵥ y → z = y) : galeDemandSet matchingUtil3 q 1 = {y} :=
  gale_singleton zero_lt_one hy ((matchingUtil3_eq hy).trans huy) hU
    (fun z hz ↦ by
      rw [one_mul, matchingUtil3_eq hz]
      exact hsl z hz ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_right _ _⟩)
    fun z hz hu ↦ heq z hz ⟨min_le_left _ _, min_le_left _ _, min_le_left _ _, min_le_right _ _⟩
      ((matchingUtil3_eq hz).symm.trans hu)
/-- At `q = ![3/10, 12/10, 1/10]`, `galeDemandSet matchingUtil3 q 1 = {![0, 103/198, 95/198]}`. -/
theorem galeDemandSet_matchingUtil3_q : galeDemandSet matchingUtil3 ![3 / 10, 12 / 10, 1 / 10] 1 =
    {(![0, 103 / 198, 95 / 198] : Fin 3 → ℝ)} :=
  m3_gale_eq _ _ (18 / 11) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num [m3Lin])
    (by norm_num) (fun z hz _ ↦ by
      norm_num [m3Lin, dotProduct, Fin.sum_univ_three]; linarith [hz 0]) fun z hz _ hu hq ↦ by
        norm_num [m3Lin, dotProduct, Fin.sum_univ_three] at hu hq
        ext j; fin_cases j <;> simp <;> linarith [hz 0]
/-- At `q' = ![3/10, 12/10, 6/10]`, `galeDemandSet matchingUtil3 q' 1 = {![5/9, 4/9, 0]}`. -/
theorem galeDemandSet_matchingUtil3_q' : galeDemandSet matchingUtil3
    ![3 / 10, 12 / 10, 6 / 10] 1 = {(![5 / 9, 4 / 9, 0] : Fin 3 → ℝ)} :=
  m3_gale_eq _ _ (5 / 3) (fun j ↦ by fin_cases j <;> norm_num) (by norm_num [m3Lin])
    (by norm_num) (fun z hz _ ↦ by
      norm_num [m3Lin, dotProduct, Fin.sum_univ_three]; linarith [hz 2]) fun z hz _ hu hq ↦ by
        norm_num [m3Lin, dotProduct, Fin.sum_univ_three] at hu hq
        ext j; fin_cases j <;> simp <;> linarith [hz 2]
/-- The three-good fractional matching utility `matchingUtil3` violates `IsGaleSubstitutes`. -/
theorem not_isGaleSubstitutes_matchingUtil3 : ¬ IsGaleSubstitutes matchingUtil3 := by
  intro hgs; have hp : ∀ {q : Fin 3 → ℝ}, (∀ j, 0 < q j) → q ∈ galePriceDomain matchingUtil3 :=
    fun h ↦ pos_prices_mem_galePriceDomain (fun j ↦ (h j).le) h
  obtain ⟨y, hm, hl⟩ := hgs.1 1 zero_lt_one ![3 / 10, 12 / 10, 6 / 10] (hp fun j ↦ by
    fin_cases j <;> norm_num) ![3 / 10, 12 / 10, 1 / 10] (hp fun j ↦ by fin_cases j <;> norm_num)
    (fun j ↦ by fin_cases j <;> norm_num) ![5 / 9, 4 / 9, 0]
    (galeDemandSet_matchingUtil3_q' ▸ Set.mem_singleton _)
  have h1 := hl 1 rfl; rw [galeDemandSet_matchingUtil3_q, Set.mem_singleton_iff] at hm
  rw [hm] at h1; norm_num at h1
/-- Raising good `2`'s price lowers good `1`'s unique Gale demand, refuting Gale-substitutes. -/
theorem exA11_matching_violates_galeSubstitutes : IsUtilityFun matchingUtil3 ∧
    (let q : Fin 3 → ℝ := ![3 / 10, 12 / 10, 1 / 10]
     let q' : Fin 3 → ℝ := ![3 / 10, 12 / 10, 6 / 10]
     q ≤ q' ∧ q 1 = q' 1 ∧ galeDemandSet matchingUtil3 q 1 = {![0, 103 / 198, 95 / 198]} ∧
       galeDemandSet matchingUtil3 q' 1 = {![5 / 9, 4 / 9, 0]} ∧ (4 / 9 : ℝ) < 103 / 198) ∧
    ¬ IsGaleSubstitutes matchingUtil3 ∧ ¬ IsSigmaGaleSubstitutes matchingUtil3 :=
  ⟨isUtilityFun_matchingUtil3, ⟨fun j ↦ by fin_cases j <;> norm_num, rfl,
    galeDemandSet_matchingUtil3_q, galeDemandSet_matchingUtil3_q', by norm_num⟩,
    not_isGaleSubstitutes_matchingUtil3, fun h ↦ not_isGaleSubstitutes_matchingUtil3 h.1⟩
end Papers.arxiv_2402_09994
