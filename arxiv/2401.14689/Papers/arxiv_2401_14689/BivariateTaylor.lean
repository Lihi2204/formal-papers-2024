module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/licenses/by/4.0/, provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Paper URL:
   https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.AnalyticBigOExt

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Bivariate Taylor Extraction, Uniqueness, `hadamard_snd`, and Remainder Pruning

Supporting analytical infrastructure for Section 5 of Berti–Maspero–Ventura (`arXiv:2401.14689`,
`PD7.tex`): bivariate Taylor remainder extraction and coefficient
uniqueness, Banach-valued second-variable Hadamard factorization `hadamard_snd`, and
`(δ, 0)`-vanishing remainder pruning (`prune_snd_zero`, `expac_prune`, `expb_prune`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set Topology
open scoped Topology

section TaylorPrune

private lemma sum_powersetCard_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : FormalMultilinearSeries ℝ (ℝ × ℝ) E) (i : ℕ) :
    ∀ {k m : ℕ} (_h : m = k),
      ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard i,
        p k (fun t ↦ if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ)) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard i,
        p m (fun t ↦ if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ)) := by
  intro k m rfl; rfl

theorem IsAnalyticBigO.exists_taylor_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : AnalyticAt ℝ f 0) (N : ℕ) :
    ∃ c : ℕ → ℕ → E, IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q -
      ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
        (q.1 ^ ij.1 * q.2 ^ ij.2) • c ij.1 ij.2) (Finset.antidiagonal N).toList := by
  have hf_copy := hf
  obtain ⟨p, r, hr⟩ := hf_copy
  have hex : ∃ ρ : NNReal, 0 < ρ ∧ (ρ : ENNReal) < r := by
    by_cases htop : r = ⊤
    · exact ⟨1, one_pos, htop ▸ ENNReal.one_lt_top⟩
    · have hrpos : 0 < r.toNNReal := ENNReal.toNNReal_pos hr.r_pos.ne' htop
      refine ⟨r.toNNReal / 2, half_pos hrpos, ?_⟩
      rw [← ENNReal.coe_toNNReal htop, ENNReal.coe_lt_coe]
      exact half_lt_self hrpos
  obtain ⟨ρ, hρpos, hρr⟩ := hex
  have hs : Summable fun n ↦ ‖p n‖ * (ρ : ℝ) ^ n :=
    p.summable_norm_mul_pow (lt_of_lt_of_le hρr hr.r_le)
  obtain ⟨M0, hM0⟩ := hs.tendsto_atTop_zero.bddAbove_range
  set M : ℝ := max M0 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hMbd : ∀ n : ℕ, ‖p n‖ * (ρ : ℝ) ^ n ≤ M := fun n ↦
    (hM0 ⟨n, rfl⟩).trans (le_max_left _ _)
  let c : ℕ → ℕ → E := fun i n ↦ ∑ s ∈ (Finset.univ : Finset (Fin (i + n))).powersetCard i,
    p (i + n) (fun t ↦ if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ))
  refine ⟨c, (IsAnalyticBigO_def _ _).2 ⟨?_, ?_⟩⟩
  · exact AnalyticAt.sub hf
      (Finset.analyticAt_fun_sum (Finset.range N) fun k _ ↦
        Finset.analyticAt_fun_sum (Finset.antidiagonal k) fun ij _ ↦
          ((((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0 : ℝ × ℝ)).pow ij.1).mul
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (0 : ℝ × ℝ)).pow ij.2)).smul
            (analyticAt_const (v := c ij.1 ij.2)))
  have hp_eq (k : ℕ) (q : ℝ × ℝ) : p k (fun _ ↦ q) =
      ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • c ij.1 ij.2 := by
    have hq : (fun _ : Fin k ↦ q) = (fun _ ↦ q.1 • ((1, 0) : ℝ × ℝ)) +
        (fun _ ↦ q.2 • ((0, 1) : ℝ × ℝ)) := by
      funext _; ext <;> simp
    rw [hq, ContinuousMultilinearMap.map_add_univ]
    have hterm (s : Finset (Fin k)) :
        p k (s.piecewise (fun _ ↦ q.1 • ((1, 0) : ℝ × ℝ)) (fun _ ↦ q.2 • ((0, 1) : ℝ × ℝ))) =
          (q.1 ^ s.card * q.2 ^ (k - s.card)) •
            p k (fun t ↦ if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ)) := by
      have hpw : s.piecewise (fun _ ↦ q.1 • ((1, 0) : ℝ × ℝ)) (fun _ ↦ q.2 • ((0, 1) : ℝ × ℝ)) =
          fun t ↦ (if t ∈ s then q.1 else q.2) •
            (if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ)) := by
        funext t; by_cases ht : t ∈ s <;> simp [Finset.piecewise, ht]
      rw [hpw, ContinuousMultilinearMap.map_smul_univ]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      congr 2
      · simp
      · simp [Finset.filter_not, Finset.card_sdiff]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (k + 1)) (g := Finset.card)
      (fun s _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using s.card_le_univ)))]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (q.1 ^ i * q.2 ^ j) • c i j)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun s ↦ s.card = i) =
        Finset.univ.powersetCard i := by
      ext s; simp
    rw [hfilt]
    simp only [c, Finset.smul_sum]
    have hsum1 : ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard i,
        (q.1 ^ s.card * q.2 ^ (k - s.card)) •
          p k (fun t ↦ if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ)) =
        ∑ s ∈ (Finset.univ : Finset (Fin k)).powersetCard i,
          (q.1 ^ i * q.2 ^ (k - i)) •
            p k (fun t ↦ if t ∈ s then ((1, 0) : ℝ × ℝ) else ((0, 1) : ℝ × ℝ)) :=
      Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.1 hs).2]
    rw [hsum1, ← Finset.smul_sum, ← Finset.smul_sum]
    congr 1
    exact sum_powersetCard_eq p i (by omega)
  refine ⟨2 * M / (ρ : ℝ) ^ N * 2 ^ N + 1, by positivity, ?_⟩
  have hρR : (0 : ℝ) < ρ := hρpos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (half_pos hρR)] with q hq
  rw [Metric.mem_ball, dist_zero_right] at hq
  have hqeb : q ∈ Metric.eball (0 : ℝ × ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 (hq.trans (half_lt_self hρR))) hρr.le
  have hsum : HasSum (fun n ↦ p n (fun _ ↦ q)) (f q) := by
    simpa using hr.hasSum_sub hqeb
  have htail : HasSum (fun m ↦ p (N + m) (fun _ ↦ q))
      (f q - ∑ k ∈ Finset.range N, p k (fun _ ↦ q)) := by
    have hh := (hasSum_nat_add_iff' N).2 hsum
    have hfun : (fun m ↦ p (m + N) (fun _ ↦ q)) = (fun m ↦ p (N + m) (fun _ ↦ q)) := by
      funext m; rw [add_comm]
    rwa [hfun] at hh
  have hbd_m (m : ℕ) :
      ‖p (N + m) (fun _ ↦ q)‖ ≤ (M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * (1 / 2 : ℝ) ^ m := by
    have h1 : ‖p (N + m) (fun _ ↦ q)‖ ≤ ‖p (N + m)‖ * ‖q‖ ^ (N + m) := by
      simpa using (p (N + m)).le_opNorm (fun _ ↦ q)
    have h2 : ‖p (N + m)‖ ≤ M / (ρ : ℝ) ^ (N + m) :=
      (le_div_iff₀ (pow_pos hρR _)).2 (hMbd (N + m))
    have hqle : ‖q‖ / (ρ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hρR two_pos]; linarith
    calc ‖p (N + m) (fun _ ↦ q)‖
        ≤ (M / (ρ : ℝ) ^ (N + m)) * ‖q‖ ^ (N + m) :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _))
      _ = (M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * (‖q‖ / (ρ : ℝ)) ^ m := by
          rw [pow_add, pow_add, div_pow]; field_simp [hρR.ne']
      _ ≤ (M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * (1 / 2 : ℝ) ^ m := by gcongr
  have hgeo : HasSum (fun m ↦ (M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * (1 / 2 : ℝ) ^ m)
      ((M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * 2) := by
    convert (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (M / (ρ : ℝ) ^ N * ‖q‖ ^ N)
    norm_num
  have hnorm_tail : ‖f q - ∑ k ∈ Finset.range N, p k (fun _ ↦ q)‖ ≤
      2 * M / (ρ : ℝ) ^ N * ‖q‖ ^ N := by
    have hs_norm : Summable fun m ↦ ‖p (N + m) (fun _ ↦ q)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_m hgeo.summable
    have hle := calc
      ‖f q - ∑ k ∈ Finset.range N, p k (fun _ ↦ q)‖
          = ‖∑' m, p (N + m) (fun _ ↦ q)‖ := by rw [htail.tsum_eq]
      _ ≤ ∑' m, ‖p (N + m) (fun _ ↦ q)‖ := norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' m, (M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * (1 / 2 : ℝ) ^ m :=
          hs_norm.tsum_le_tsum hbd_m hgeo.summable
      _ = (M / (ρ : ℝ) ^ N * ‖q‖ ^ N) * 2 := hgeo.tsum_eq
    exact hle.trans_eq (by ring)
  have hqpow : ‖q‖ ^ N ≤ (2 : ℝ) ^ N *
      ((Finset.antidiagonal N).toList.map fun mn ↦ |q.1| ^ mn.1 * |q.2| ^ mn.2).sum := by
    have hqle : ‖q‖ ≤ |q.1| + |q.2| := by
      rw [Prod.norm_def]; exact max_le (le_add_of_nonneg_right (abs_nonneg _))
        (le_add_of_nonneg_left (abs_nonneg _))
    calc ‖q‖ ^ N ≤ (|q.1| + |q.2|) ^ N := pow_le_pow_left₀ (norm_nonneg _) hqle N
      _ = ∑ k ∈ Finset.range (N + 1), |q.1| ^ k * |q.2| ^ (N - k) * (N.choose k : ℝ) :=
          add_pow _ _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ N * (|q.1| ^ k * |q.2| ^ (N - k)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hch : (N.choose k : ℝ) ≤ (2 : ℝ) ^ N := by
            exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk).trans_eq
              (Nat.sum_range_choose N)
          rw [mul_comm ((2 : ℝ) ^ N)]
          exact mul_le_mul_of_nonneg_left hch (by positivity)
      _ = (2 : ℝ) ^ N * ∑ ij ∈ Finset.antidiagonal N, |q.1| ^ ij.1 * |q.2| ^ ij.2 := by
          rw [← Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ |q.1| ^ i * |q.2| ^ j)]
      _ = (2 : ℝ) ^ N *
            ((Finset.antidiagonal N).toList.map fun mn ↦ |q.1| ^ mn.1 * |q.2| ^ mn.2).sum := by
          congr 1; simp
  have hpoly : ∑ k ∈ Finset.range N, p k (fun _ ↦ q) =
      ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
        (q.1 ^ ij.1 * q.2 ^ ij.2) • c ij.1 ij.2 :=
    Finset.sum_congr rfl fun k _ ↦ hp_eq k q
  rw [← hpoly]
  have hsum0 := monoSum_nonneg (Finset.antidiagonal N).toList q
  rw [monoSum_def] at hsum0
  calc ‖f q - ∑ k ∈ Finset.range N, p k (fun _ ↦ q)‖
      ≤ 2 * M / (ρ : ℝ) ^ N * ‖q‖ ^ N := hnorm_tail
    _ ≤ 2 * M / (ρ : ℝ) ^ N * ((2 : ℝ) ^ N *
        ((Finset.antidiagonal N).toList.map fun mn ↦ |q.1| ^ mn.1 * |q.2| ^ mn.2).sum) := by
          gcongr
    _ ≤ (2 * M / (ρ : ℝ) ^ N * 2 ^ N + 1) *
        ((Finset.antidiagonal N).toList.map fun mn ↦ |q.1| ^ mn.1 * |q.2| ^ mn.2).sum := by
          nlinarith

private lemma normed_poly_eq_zero_of_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (v : ℕ → E) {C : ℝ}
    (hbd : ∀ᶠ t : ℝ in 𝓝 0, ‖∑ k ∈ Finset.range m, t ^ k • v k‖ ≤ C * |t| ^ m) :
    ∀ k < m, v k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsum_eq (t : ℝ) :
        ∑ i ∈ Finset.range m, t ^ i • v i =
          t ^ k • (v k + t • ∑ i ∈ Finset.Ico (k + 1) m, t ^ (i - (k + 1)) • v i) := by
      have hsplit : Finset.range m = Finset.Ico 0 k ∪ Finset.Ico k m := by
        rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) hk.le, Nat.Ico_zero_eq_range]
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 k m),
        Nat.Ico_zero_eq_range]
      have hz : ∑ i ∈ Finset.range k, t ^ i • v i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' := Finset.mem_range.1 hi
          rw [ih i hi' (hi'.trans hk), smul_zero]
      rw [hz, zero_add, ← Finset.insert_Ico_succ_left_eq_Ico hk,
        Finset.sum_insert (by simp)]
      change t ^ k • v k + ∑ i ∈ Finset.Ico (k + 1) m, t ^ i • v i = _
      rw [smul_add, smul_smul, ← pow_succ, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : k + 1 ≤ i := (Finset.mem_Ico.1 hi).1
      rw [smul_smul, ← pow_add, show (k + 1) + (i - (k + 1)) = i by omega]
    let tail : ℝ → E := fun t ↦ v k + t • ∑ i ∈ Finset.Ico (k + 1) m, t ^ (i - (k + 1)) • v i
    have hcont : ContinuousAt (fun t ↦ ‖tail t‖) 0 := by
      dsimp only [tail]
      fun_prop
    have hlim1 : Tendsto (fun t ↦ ‖tail t‖) (𝓝[≠] (0 : ℝ)) (𝓝 ‖v k‖) := by
      have h0 : ‖tail 0‖ = ‖v k‖ := by simp [tail]
      exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun t : ℝ ↦ C * |t| ^ (m - k)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hpos : 0 < m - k := by omega
      have h0 : C * |(0 : ℝ)| ^ (m - k) = 0 := by simp [zero_pow hpos.ne']
      have ht : Tendsto (fun t : ℝ ↦ C * |t| ^ (m - k)) (𝓝 (0 : ℝ))
          (𝓝 (C * |(0 : ℝ)| ^ (m - k))) :=
        tendsto_const_nhds.mul ((continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.pow (m - k))
      rw [h0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖tail t‖ ≤ C * |t| ^ (m - k) := by
      filter_upwards [nhdsWithin_le_nhds hbd, self_mem_nhdsWithin] with t ht htne
      change t ≠ 0 at htne
      rw [hsum_eq t, norm_smul, Real.norm_eq_abs, abs_pow] at ht
      have htk : 0 < |t| ^ k := pow_pos (abs_pos.2 htne) k
      have hm_eq : |t| ^ m = |t| ^ k * |t| ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
      rw [hm_eq, mul_left_comm] at ht
      exact le_of_mul_le_mul_left ht htk
    have hnv : ‖v k‖ ≤ 0 := le_of_tendsto_of_tendsto hlim1 hlim2 hle
    exact norm_le_zero_iff.1 hnv

theorem IsAnalyticBigO.poly_coeff_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (a : ℕ → ℕ → E) {M : List (ℕ × ℕ)} (hM : ∀ mn ∈ M, N ≤ mn.1 + mn.2)
    (h : IsAnalyticBigO (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
      (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2) M) :
    ∀ i n : ℕ, i + n < N → a i n = 0 := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨_, C, hC, hbd⟩
  have hhom (u v : ℝ) (k : ℕ) (hk : k < N) :
      ∑ ij ∈ Finset.antidiagonal k, (u ^ ij.1 * v ^ ij.2) • a ij.1 ij.2 = 0 := by
    let w : ℕ → E := fun k ↦ ∑ ij ∈ Finset.antidiagonal k, (u ^ ij.1 * v ^ ij.2) • a ij.1 ij.2
    have ht : Tendsto (fun t : ℝ ↦ (t * u, t * v)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa using ((continuous_id.mul_const u).prodMk
        (continuous_id.mul_const v)).continuousAt (x := (0 : ℝ)) |>.tendsto
    let K : ℝ := C * ((M.map fun mn ↦ |u| ^ mn.1 * |v| ^ mn.2).sum + 1)
    have hbd_t : ∀ᶠ t : ℝ in 𝓝 0, ‖∑ j ∈ Finset.range N, t ^ j • w j‖ ≤ K * |t| ^ N := by
      filter_upwards [ht.eventually hbd, Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht' hball
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
      have hpoly : ∑ j ∈ Finset.range N, t ^ j • w j = ∑ j ∈ Finset.range N,
          ∑ ij ∈ Finset.antidiagonal j, ((t * u) ^ ij.1 * (t * v) ^ ij.2) • a ij.1 ij.2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [w, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hsum := Finset.mem_antidiagonal.1 hij
        rw [smul_smul, mul_pow, mul_pow, ← hsum, pow_add]
        congr 1; ring
      rw [hpoly]
      have hms : monoSum M (t * u, t * v) ≤
          ((M.map fun mn ↦ |u| ^ mn.1 * |v| ^ mn.2).sum + 1) * |t| ^ N := by
        have h1 : monoSum M (t * u, t * v) ≤
            (M.map fun mn ↦ |u| ^ mn.1 * |v| ^ mn.2).sum * |t| ^ N := by
          clear ht' hpoly hbd h
          induction M with
          | nil => simp [monoSum_def]
          | cons mn L ih =>
            simp only [monoSum_def, List.map_cons, List.sum_cons, add_mul] at ih ⊢
            have hle1 : |t * u| ^ mn.1 * |t * v| ^ mn.2 ≤
                (|u| ^ mn.1 * |v| ^ mn.2) * |t| ^ N := by
              rw [abs_mul, abs_mul, mul_pow, mul_pow]
              have hpw : |t| ^ mn.1 * |u| ^ mn.1 * (|t| ^ mn.2 * |v| ^ mn.2) =
                  (|u| ^ mn.1 * |v| ^ mn.2) * |t| ^ (mn.1 + mn.2) := by rw [pow_add]; ring
              rw [hpw]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (abs_nonneg _) hball.le (hM mn List.mem_cons_self))
                (by positivity)
            exact add_le_add hle1 (ih fun m' hm' ↦ hM m' (List.mem_cons_of_mem _ hm'))
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have ht'' : ‖∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
          ((t * u) ^ ij.1 * (t * v) ^ ij.2) • a ij.1 ij.2‖ ≤ C * monoSum M (t * u, t * v) := by
        rw [monoSum_def]; exact ht'
      exact ht''.trans ((mul_le_mul_of_nonneg_left hms hC.le).trans_eq (by ring))
    exact normed_poly_eq_zero_of_isBigO w hbd_t k hk
  intro i n hin
  let k := i + n
  have hk : k < N := hin
  let v : ℕ → E := fun j ↦ a j (k - j)
  have hv_zero (u : ℝ) : ∑ j ∈ Finset.range (k + 1), u ^ j • v j = 0 := by
    have h0 := hhom u 1 k hk
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a' b' ↦ (u ^ a' * (1 : ℝ) ^ b') • a a' b')] at h0
    simpa [v] using h0
  have hbd_u : ∀ᶠ u : ℝ in 𝓝 0, ‖∑ j ∈ Finset.range (k + 1), u ^ j • v j‖ ≤ 0 * |u| ^ (k + 1) :=
    .of_forall fun u ↦ by simp [hv_zero u]
  have hres := normed_poly_eq_zero_of_isBigO v hbd_u i (Nat.lt_succ_of_le (by omega))
  simpa [v, k, Nat.add_sub_cancel_left] using hres

theorem IsAnalyticBigO.taylor_coeff_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (a b : ℕ → ℕ → E) {M₁ M₂ : List (ℕ × ℕ)} (hM₁ : ∀ mn ∈ M₁, N ≤ mn.1 + mn.2)
    (hM₂ : ∀ mn ∈ M₂, N ≤ mn.1 + mn.2) {f : ℝ × ℝ → E}
    (h₁ : IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - ∑ k ∈ Finset.range N,
      ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2) M₁)
    (h₂ : IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - ∑ k ∈ Finset.range N,
      ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • b ij.1 ij.2) M₂) :
    ∀ i n : ℕ, i + n < N → a i n = b i n := by
  have h1d := h₁.mono_deg hM₁
  have h2d := h₂.mono_deg hM₂
  have hdiff : IsAnalyticBigO (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.range N,
      ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • (b ij.1 ij.2 - a ij.1 ij.2))
      (Finset.antidiagonal N).toList := by
    refine (h1d.sub h2d).congr (.of_forall fun q ↦ ?_)
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  intro i n hin
  have hz := IsAnalyticBigO.poly_coeff_eq_zero N (fun x y ↦ b x y - a x y)
    (fun mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge) hdiff i n hin
  exact (sub_eq_zero.1 hz).symm

theorem IsAnalyticBigO.taylor_approx_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (a b : ℕ → ℕ → E) {f : ℝ × ℝ → E}
    (h₁ : IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - ∑ k ∈ Finset.range N,
      ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2)
      (Finset.antidiagonal N).toList)
    (h₂ : IsAnalyticBigO (fun q : ℝ × ℝ ↦ f q - ∑ k ∈ Finset.range N,
      ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • b ij.1 ij.2)
      (Finset.antidiagonal N).toList) :
    ∀ i n : ℕ, i + n < N → a i n = b i n :=
  IsAnalyticBigO.taylor_coeff_unique N a b
    (fun _mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge)
    (fun _mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge) h₁ h₂

/-- One-step Banach-valued Hadamard factorization in the second variable near `0`. -/
theorem hadamard_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ × ℝ → E} (hf : AnalyticAt ℝ f 0) :
    ∃ q : ℝ × ℝ → E, AnalyticAt ℝ q 0 ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 0, f p = f (p.1, 0) + p.2 • q p := by
  let L : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    ((1, 0) : ℝ × ℝ) + (t • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0, 1) : ℝ × ℝ)
  have hLa (t : ℝ) (p : ℝ × ℝ) : L t p = (p.1, t * p.2) := by ext <;> simp [L, smul_eq_mul]
  have hnm (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (p : ℝ × ℝ) : max |p.1| |t * p.2| ≤ max |p.1| |p.2| := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact max_le (le_max_left _ _)
      ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (le_max_right _ _))
  let D₂ : ℝ × ℝ → E := fun p ↦ fderiv ℝ f p (0, 1)
  let q : ℝ × ℝ → E := fun p ↦ ∫ t in (0 : ℝ)..1, D₂ (L t p)
  have hD₂ : AnalyticAt ℝ D₂ 0 :=
    ((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).analyticAt _).comp hf.fderiv
  have hq : AnalyticAt ℝ q 0 := by
    refine (hD₂.intervalIntegral_comp (by fun_prop : Continuous L).aestronglyMeasurable
      (.of_forall fun t ht ↦ (L t).opNorm_le_bound zero_le_one fun p ↦ ?_)).congr
      (.of_forall fun p ↦ intervalIntegral.integral_congr fun t _ ↦ by rw [zero_add, sub_zero])
    rw [hLa, one_mul]
    exact hnm t (Ioc_subset_Icc_self <| by rwa [uIoc_of_le zero_le_one] at ht) p
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  refine ⟨q, hq, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with p hp
  have hmem (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : (p.1, t * p.2) ∈ Metric.ball 0 ρ := by
    rw [Set.uIcc_of_le zero_le_one] at ht; rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    exact lt_of_le_of_lt (hnm t ht p) hp
  have hderiv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ ↦ f (p.1, s * p.2)) (p.2 • D₂ (p.1, t * p.2)) t := by
    have hf1 := ((hasDerivAt_const t p.1).hasFDerivAt).prodMk
      (((hasDerivAt_id t).mul_const p.2).hasFDerivAt)
    have hf' := ((hball _ (hmem t ht)).differentiableAt.hasFDerivAt.comp t hf1).hasDerivAt
    have hvec : (((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ p.2)) (1 : ℝ)) =
        p.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    convert hf' using 1
    · rfl
    · simp only [D₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
      rw [show ((0 : ℝ), p.2) = p.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_smul]
  have hcont : ContinuousOn (fun t : ℝ ↦ p.2 • D₂ (p.1, t * p.2)) (Set.uIcc 0 1) := fun t ht ↦
    (continuousAt_const.smul (ContinuousAt.comp_of_eq
      (((ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ)).analyticAt _).comp
        (hball _ (hmem t ht)).fderiv).continuousAt
      (by fun_prop : Continuous fun s ↦ (p.1, s * p.2)).continuousAt rfl)).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_smul] at hftc
  simp only [q, hLa, one_mul, zero_mul] at hftc ⊢
  exact eq_add_of_sub_eq' hftc.symm

theorem IsAnalyticBigO.prune_snd_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {R : ℝ × ℝ → E} {N : ℕ} (hN : 1 ≤ N)
    (hR : IsAnalyticBigO R (Finset.antidiagonal N).toList)
    (hR0 : ∀ᶠ δ : ℝ in 𝓝 0, R (δ, 0) = 0) :
    IsAnalyticBigO R ((Finset.antidiagonal (N - 1)).toList.map fun mn ↦ (mn.1, mn.2 + 1)) := by
  obtain ⟨Q, hQa, hQ⟩ := hadamard_snd hR.analyticAt
  have hRQ : R =ᶠ[𝓝 0] fun p ↦ p.2 • Q p := by
    filter_upwards [hQ, continuous_fst.continuousAt.tendsto.eventually hR0] with p hp hp0
    rw [hp, hp0, zero_add]
  obtain ⟨c, hQc⟩ := IsAnalyticBigO.exists_taylor_poly hQa (N - 1)
  let P : ℝ × ℝ → E := fun q ↦ ∑ k ∈ Finset.range (N - 1),
    ∑ ij ∈ Finset.antidiagonal k, (q.1 ^ ij.1 * q.2 ^ ij.2) • c ij.1 ij.2
  let R_Q : ℝ × ℝ → E := fun q ↦ Q q - P q
  have hRQ_big : IsAnalyticBigO (fun p ↦ p.2 • R_Q p)
      ((Finset.antidiagonal (N - 1)).toList.map fun mn ↦ (mn.1, mn.2 + 1)) := by
    have hsm : IsAnalyticBigO (fun p ↦ (p.1 ^ 0 * p.2 ^ 1) • R_Q p)
        (prodMonomials [(0, 1)] (Finset.antidiagonal (N - 1)).toList) := by
      simpa using IsAnalyticBigO.bilinear (ContinuousLinearMap.lsmul ℝ ℝ (E := E))
        (IsAnalyticBigO.monomial 0 1) hQc
    refine (hsm.congr (.of_forall fun p ↦ by simp [R_Q])).mono_monomial ?_
    intro mn hmn
    simp only [prodMonomials_def, List.mem_map, List.mem_product, List.mem_singleton, Prod.exists]
      at hmn
    rcases hmn with ⟨a, b, m, n, ⟨⟨rfl, rfl⟩, hmn'⟩, rfl⟩
    exact ⟨(m, n + 1), List.mem_map.2 ⟨(m, n), hmn', rfl⟩, by omega, by omega⟩
  let a : ℕ → ℕ → E := fun i n ↦ if n = 0 then 0 else c i (n - 1)
  have hP_eq (q : ℝ × ℝ) : q.2 • P q = ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
      (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2 := by
    have hN' : N = (N - 1) + 1 := by omega
    rw [hN', Finset.sum_range_succ']
    have h0 : ∑ ij ∈ Finset.antidiagonal 0, (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2 = 0 := by
      simp [a]
    rw [h0, add_zero]
    simp only [P, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ (q.1 ^ i * q.2 ^ j) • a i j),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ q.2 • (q.1 ^ i * q.2 ^ j) • c i j),
      Finset.sum_range_succ (n := k + 1)]
    have hlast : (q.1 ^ (k + 1) * q.2 ^ ((k + 1) - (k + 1))) •
        a (k + 1) ((k + 1) - (k + 1)) = 0 := by
      simp [a]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i < k + 1 := Finset.mem_range.1 hi
    have hsub : k + 1 - i = (k - i) + 1 := by omega
    rw [hsub]
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, smul_smul, pow_succ]
    congr 1; ring
  have hP_big : IsAnalyticBigO (fun q ↦ ∑ k ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal k,
      (q.1 ^ ij.1 * q.2 ^ ij.2) • a ij.1 ij.2) (Finset.antidiagonal N).toList := by
    have hRQ_deg : IsAnalyticBigO (fun p ↦ p.2 • R_Q p) (Finset.antidiagonal N).toList :=
      hRQ_big.mono_deg fun mn hmn ↦ by
        obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hmn
        have hsum := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hab)
        omega
    refine (hR.sub hRQ_deg).congr ?_
    filter_upwards [hRQ] with q hq
    rw [hq, ← smul_sub]
    dsimp only [R_Q]
    rw [sub_sub_cancel, hP_eq q]
  have ha0 : ∀ i n : ℕ, i + n < N → a i n = 0 :=
    IsAnalyticBigO.poly_coeff_eq_zero N a
      (fun mn hmn ↦ (Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn)).ge) hP_big
  have hP0 : ∀ q : ℝ × ℝ, P q = 0 := fun q ↦
    Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun ij hij ↦ by
      have hk' : k < N - 1 := Finset.mem_range.1 hk
      have hij' : ij.1 + ij.2 = k := Finset.mem_antidiagonal.1 hij
      have hcz : c ij.1 ij.2 = 0 := by
        simpa [a] using ha0 ij.1 (ij.2 + 1) (by omega)
      simp [hcz]
  exact hRQ_big.congr (by filter_upwards [hRQ] with q hq; simp [R_Q, hP0 q, hq])

theorem IsAnalyticBigO.expac_prune {f : ℝ × ℝ → ℝ} (_hf : AnalyticAt ℝ f 0) (c : ℕ → ℕ → ℝ)
    (hf_exp : IsAnalyticBigO (fun p : ℝ × ℝ ↦ f p - ∑ k ∈ Finset.range 3,
      ∑ ij ∈ Finset.antidiagonal k, p.1 ^ ij.1 * p.2 ^ ij.2 * c ij.1 ij.2)
      (Finset.antidiagonal 3).toList)
    (hc01 : c 0 1 = 0) (hc11 : c 1 1 = 0) :
    IsAnalyticBigO (fun p : ℝ × ℝ ↦ f p - (f (p.1, 0) + c 0 2 * p.2 ^ 2))
      [(0, 3), (1, 2), (2, 1)] := by
  have hpoly (p : ℝ × ℝ) : ∑ k ∈ Finset.range 3, ∑ ij ∈ Finset.antidiagonal k,
      p.1 ^ ij.1 * p.2 ^ ij.2 * c ij.1 ij.2 =
      c 0 0 + c 1 0 * p.1 + c 2 0 * p.1 ^ 2 + c 0 2 * p.2 ^ 2 := by
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (0, 1) ∉ {(1, 0)}),
      Finset.sum_insert (by decide : (0, 2) ∉ {(1, 1), (2, 0)}),
      Finset.sum_insert (by decide : (1, 1) ∉ {(2, 0)})]
    rw [hc01, hc11]; ring
  have hf_exp' : IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ f p - (c 0 0 + c 1 0 * p.1 + c 2 0 * p.1 ^ 2 + c 0 2 * p.2 ^ 2))
      (Finset.antidiagonal 3).toList :=
    hf_exp.congr (.of_forall fun p ↦ by dsimp only; rw [hpoly p])
  have hf0 : IsAnalyticBigO1 (fun δ : ℝ ↦ f (δ, 0) - (c 0 0 + c 1 0 * δ + c 2 0 * δ ^ 2)) 3 :=
    (hf_exp'.comp_fst_zero (m := 3) fun mn hmn _hnz ↦ by
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn); omega).congr
      (.of_forall fun δ ↦ by simp)
  have hf0_deg : IsAnalyticBigO (fun p : ℝ × ℝ ↦ f (p.1, 0) -
      (c 0 0 + c 1 0 * p.1 + c 2 0 * p.1 ^ 2)) (Finset.antidiagonal 3).toList :=
    (IsAnalyticBigO.of_isAnalyticBigO1_fst hf0).mono_monomial fun mn hmn ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
      subst hmn
      exact ⟨(3, 0), Finset.mem_toList.2 (Finset.mem_antidiagonal.2 rfl), le_rfl, le_rfl⟩
  let R : ℝ × ℝ → ℝ := fun p ↦ f p - (f (p.1, 0) + c 0 2 * p.2 ^ 2)
  have hR3 : IsAnalyticBigO R (Finset.antidiagonal 3).toList :=
    (hf_exp'.sub hf0_deg).congr (.of_forall fun p ↦ by simp only [R]; ring)
  have hR0 : ∀ᶠ δ : ℝ in 𝓝 0, R (δ, 0) = 0 := .of_forall fun δ ↦ by simp [R]
  exact (hR3.prune_snd_zero (by decide) hR0).mono_monomial fun mn hmn ↦ by
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hmn
    have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hab)
    rcases (by omega : ab.1 = 0 ∨ ab.1 = 1 ∨ ab.1 = 2) with h | h | h
    · exact ⟨(0, 3), by simp, by omega, by omega⟩
    · exact ⟨(1, 2), by simp, by omega, by omega⟩
    · exact ⟨(2, 1), by simp, by omega, by omega⟩

theorem IsAnalyticBigO.expb_prune {f : ℝ × ℝ → ℝ} (_hf : AnalyticAt ℝ f 0)
    (hf0 : ∀ᶠ δ : ℝ in 𝓝 0, f (δ, 0) = 0) (c : ℕ → ℕ → ℝ)
    (hf_exp : IsAnalyticBigO (fun p : ℝ × ℝ ↦ f p - ∑ k ∈ Finset.range 5,
      ∑ ij ∈ Finset.antidiagonal k, p.1 ^ ij.1 * p.2 ^ ij.2 * c ij.1 ij.2)
      (Finset.antidiagonal 5).toList)
    (hc01 : c 0 1 = 0) (hc11 : c 1 1 = 0) (hc21 : c 2 1 = 0) (hc03 : c 0 3 = 0) :
    IsAnalyticBigO (fun p : ℝ × ℝ ↦ f p -
      (c 0 2 * p.2 ^ 2 + c 1 2 * p.1 * p.2 ^ 2 + c 0 4 * p.2 ^ 4))
      [(0, 5), (1, 3), (2, 2), (3, 1)] := by
  have hsum_fst (δ : ℝ) : ∑ k ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal k,
      δ ^ ij.1 * (0 : ℝ) ^ ij.2 * c ij.1 ij.2 =
      ∑ k ∈ Finset.range 5, δ ^ k * c k 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ δ ^ i * (0 : ℝ) ^ j * c i j), Finset.sum_range_succ]
    have hz : ∑ i ∈ Finset.range k, δ ^ i * (0 : ℝ) ^ (k - i) * c i (k - i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hik : i < k := Finset.mem_range.1 hi
        rw [zero_pow (by omega), mul_zero, zero_mul]
    simp [hz]
  have h01 : IsAnalyticBigO1 (fun δ : ℝ ↦ ∑ k ∈ Finset.range 5, δ ^ k • (-c k 0)) 5 := by
    have hfst := hf_exp.comp_fst_zero (m := 5) fun mn hmn _hnz ↦ by
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hmn); omega
    refine hfst.congr ?_
    filter_upwards [hf0] with δ hδ
    simp only [hδ, zero_sub, hsum_fst, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
  rcases (IsAnalyticBigO1_def _ _).1 h01 with ⟨_, C, _, hbd⟩
  have hck0 : ∀ k < 5, c k 0 = 0 := fun k hk ↦
    neg_eq_zero.1 (normed_poly_eq_zero_of_isBigO (fun j ↦ -c j 0) hbd k hk)
  have hc00 := hck0 0 (by decide)
  have hc10 := hck0 1 (by decide)
  have hc20 := hck0 2 (by decide)
  have hc30 := hck0 3 (by decide)
  have hc40 := hck0 4 (by decide)
  have hpoly (p : ℝ × ℝ) : ∑ k ∈ Finset.range 5, ∑ ij ∈ Finset.antidiagonal k,
      p.1 ^ ij.1 * p.2 ^ ij.2 * c ij.1 ij.2 =
      (c 0 2 * p.2 ^ 2 + c 1 2 * p.1 * p.2 ^ 2 + c 0 4 * p.2 ^ 4) +
        (c 3 1 * p.1 ^ 3 * p.2 + c 2 2 * p.1 ^ 2 * p.2 ^ 2 + c 1 3 * p.1 * p.2 ^ 3) := by
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
    have h3 : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
    have h4 : Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2, h3, h4]
    simp only [Finset.sum_singleton, Finset.sum_insert (by decide : (0, 1) ∉ {(1, 0)}),
      Finset.sum_insert (by decide : (0, 2) ∉ {(1, 1), (2, 0)}),
      Finset.sum_insert (by decide : (1, 1) ∉ {(2, 0)}),
      Finset.sum_insert (by decide : (0, 3) ∉ {(1, 2), (2, 1), (3, 0)}),
      Finset.sum_insert (by decide : (1, 2) ∉ {(2, 1), (3, 0)}),
      Finset.sum_insert (by decide : (2, 1) ∉ {(3, 0)}),
      Finset.sum_insert (by decide : (0, 4) ∉ {(1, 3), (2, 2), (3, 1), (4, 0)}),
      Finset.sum_insert (by decide : (1, 3) ∉ {(2, 2), (3, 1), (4, 0)}),
      Finset.sum_insert (by decide : (2, 2) ∉ {(3, 1), (4, 0)}),
      Finset.sum_insert (by decide : (3, 1) ∉ {(4, 0)})]
    rw [hc00, hc10, hc20, hc30, hc40, hc01, hc11, hc21, hc03]
    ring
  let R' : ℝ × ℝ → ℝ := fun p ↦ f p -
    (c 0 2 * p.2 ^ 2 + c 1 2 * p.1 * p.2 ^ 2 + c 0 4 * p.2 ^ 4 +
      (c 3 1 * p.1 ^ 3 * p.2 + c 2 2 * p.1 ^ 2 * p.2 ^ 2 + c 1 3 * p.1 * p.2 ^ 3))
  have hR'5 : IsAnalyticBigO R' (Finset.antidiagonal 5).toList :=
    hf_exp.congr (.of_forall fun p ↦ by simp only [R']; rw [hpoly p])
  have hR'0 : ∀ᶠ δ : ℝ in 𝓝 0, R' (δ, 0) = 0 := by
    filter_upwards [hf0] with δ hδ; simp [R', hδ]
  have hR'pr : IsAnalyticBigO R' [(0, 5), (1, 3), (2, 2), (3, 1)] :=
    (hR'5.prune_snd_zero (by decide) hR'0).mono_monomial fun mn hmn ↦ by
      obtain ⟨ab, hab, rfl⟩ := List.mem_map.1 hmn
      have hs := Finset.mem_antidiagonal.1 (Finset.mem_toList.1 hab)
      rcases (by omega : ab.1 = 0 ∨ ab.1 = 1 ∨ ab.1 = 2 ∨ 3 ≤ ab.1) with h | h | h | h
      · exact ⟨(0, 5), by simp, by omega, by omega⟩
      · exact ⟨(1, 3), by simp, by omega, by omega⟩
      · exact ⟨(2, 2), by simp, by omega, by omega⟩
      · exact ⟨(3, 1), by simp, by omega, by omega⟩
  have h31 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ c 3 1 * p.1 ^ 3 * p.2)
      [(0, 5), (1, 3), (2, 2), (3, 1)] :=
    (((IsAnalyticBigO.monomial 3 1).smul (c 3 1)).congr (.of_forall fun p ↦ by
      simp [smul_eq_mul]; ring)).mono_monomial fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        subst hmn; exact ⟨(3, 1), by simp, le_rfl, le_rfl⟩
  have h22 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ c 2 2 * p.1 ^ 2 * p.2 ^ 2)
      [(0, 5), (1, 3), (2, 2), (3, 1)] :=
    (((IsAnalyticBigO.monomial 2 2).smul (c 2 2)).congr (.of_forall fun p ↦ by
      simp [smul_eq_mul]; ring)).mono_monomial fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        subst hmn; exact ⟨(2, 2), by simp, le_rfl, le_rfl⟩
  have h13 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ c 1 3 * p.1 * p.2 ^ 3)
      [(0, 5), (1, 3), (2, 2), (3, 1)] :=
    (((IsAnalyticBigO.monomial 1 3).smul (c 1 3)).congr (.of_forall fun p ↦ by
      simp [smul_eq_mul]; ring)).mono_monomial fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        subst hmn; exact ⟨(1, 3), by simp, le_rfl, le_rfl⟩
  exact (hR'pr.add ((h31.add h22).add h13)).congr (.of_forall fun p ↦ by simp only [R']; ring)

end TaylorPrune

end Papers.arxiv_2401_14689

end
