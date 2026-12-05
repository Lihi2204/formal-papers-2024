module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09430.ClassicalTopologies

import Mathlib.Analysis.PSeries

/-!
# Cesàro Sequence Spaces `ces_p` (Example 2.d.7 & Table 2, Row 5)

Formalization of Cesàro sequence spaces `CesaroSeqSpace p hp` (`1 ≤ p ≤ ∞`) from
`arXiv:2411.09430` (`main.tex` lines 798--815, 2421, 2514--2517): triviality `ces_1 = {0}`
(`cesaroSeqSpace_one_subsingleton`, `not_memCesaro_one_single`), Banach sequence space structure
for `1 < p ≤ ∞`, and `H(point-wise) ↔ H(weak) ↔ p ≠ ∞`.
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

private lemma completeSpace_of_seq {E : Type*} [NormedAddCommGroup E]
    (toSeq : E → ℕ → ℝ) (h_ext : ∀ x y : E, (∀ k, toSeq x k = toSeq y k) → x = y)
    (h_add : ∀ x y k, toSeq (x + y) k = toSeq x k + toSeq y k)
    (h_sub : ∀ x y k, toSeq (x - y) k = toSeq x k - toSeq y k)
    (h_bd : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ x : E, |toSeq x k| ≤ C * ‖x‖)
    (h_tail : ∀ (u : ℕ → E) (z : ℕ → ℝ), CauchySeq u →
      (∀ k, Tendsto (fun m ↦ toSeq (u m) k) atTop (𝓝 (z k))) → ∀ {ε : ℝ}, 0 < ε →
      ∃ N, ∀ n ≥ N, ∃ y : E, (∀ k, toSeq y k = z k - toSeq (u n) k) ∧ ‖y‖ ≤ ε) :
    CompleteSpace E := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
  choose z hz using fun k ↦ cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨C, hC, hCk⟩ := h_bd k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC)
    exact ⟨N, fun m hm n hn ↦ by
      rw [Real.dist_eq, ← h_sub (u m) (u n) k]
      exact (hCk _).trans_lt ((lt_div_iff₀' hC).mp (by simpa [dist_eq_norm] using hN m hm n hn))⟩
  obtain ⟨N₁, hN₁⟩ := h_tail u z hu hz one_pos; obtain ⟨y₁, hy₁, _⟩ := hN₁ N₁ le_rfl
  refine ⟨y₁ + u N₁, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_tail u z hu hz (half_pos hε)
  refine ⟨N, fun n hn ↦ let ⟨y, hy, hyn⟩ := hN n hn; ?_⟩
  rw [dist_comm, dist_eq_norm, ← h_ext y (y₁ + u N₁ - u n) fun k ↦ by
    rw [hy, h_sub, h_add, hy₁]; ring]
  exact hyn.trans_lt (half_lt_self hε)

/-- Coordinatewise Cesàro mean sequence `(1 / (n + 1)) ∑_{k=0}^n |f k|` (`main.tex` lines
802--813). -/
def cesaroAbs (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑ k ∈ Finset.range (n + 1), |f k|) / (n + 1 : ℝ)

/-- Membership predicate for the Cesàro sequence space `ces_p` (`main.tex` lines 802--813). -/
def MemCesaro (p : ℝ≥0∞) (f : ℕ → ℝ) : Prop := Memℓp (cesaroAbs f) p

/-- Cesàro sequence space `ces_p` (`main.tex` lines 798--815) over `ℕ` for `1 ≤ p ≤ ∞`. -/
@[ext] structure CesaroSeqSpace (p : ℝ≥0∞) (hp : 1 ≤ p) where
  /-- Underlying scalar sequence. -/
  toFun : ℕ → ℝ
  /-- Membership condition `MemCesaro p toFun`. -/
  mem' : MemCesaro p toFun

section CesaroCore
open CesaroSeqSpace (ext)
variable {p : ℝ≥0∞} {hp : 1 ≤ p}

instance CesaroSeqSpace.instCoeFun : CoeFun (CesaroSeqSpace p hp) (fun _ ↦ ℕ → ℝ) := ⟨(·.toFun)⟩
@[simp] theorem CesaroSeqSpace.mk_apply (f : ℕ → ℝ) (hf : MemCesaro p f) (n : ℕ) :
    (⟨f, hf⟩ : CesaroSeqSpace p hp) n = f n := rfl
@[simp] theorem memCesaro_iff {p : ℝ≥0∞} {f : ℕ → ℝ} :
    MemCesaro p f ↔ Memℓp (cesaroAbs f) p := Iff.rfl

private lemma cesaroAbs_nn (f : ℕ → ℝ) (n : ℕ) : 0 ≤ cesaroAbs f n :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
private lemma cesaroAbs_smul (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    cesaroAbs (c • f) n = |c| * cesaroAbs f n := by
  simp only [cesaroAbs, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, mul_div_assoc]
private lemma cesaroAbs_add_le (f g : ℕ → ℝ) (n : ℕ) :
    cesaroAbs (f + g) n ≤ cesaroAbs f n + cesaroAbs g n :=
  (div_le_div_of_nonneg_right ((Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _).trans_eq
    Finset.sum_add_distrib) (by positivity)).trans_eq (add_div _ _ _)
private lemma cesaroAbs_mono {f g : ℕ → ℝ} (h : ∀ k, |f k| ≤ |g k|) (n : ℕ) :
    cesaroAbs f n ≤ cesaroAbs g n :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ h k) (by positivity)
private lemma abs_le_mul_cesaroAbs (f : ℕ → ℝ) (k : ℕ) :
    |f k| ≤ (k + 1 : ℝ) * cesaroAbs f k := (Finset.single_le_sum (fun i _ ↦ abs_nonneg (f i))
  (Finset.mem_range.mpr k.lt_succ_self)).trans_eq (mul_div_cancel₀ _ (by positivity)).symm

theorem memCesaro_zero : MemCesaro p 0 := by
  rw [memCesaro_iff, show (cesaroAbs 0 : ℕ → ℝ) = 0 from funext fun _ ↦ by simp [cesaroAbs]]
  exact zero_memℓp
theorem memCesaro_mono {f g : ℕ → ℝ} (hf : MemCesaro p f) (h : ∀ k, |g k| ≤ |f k|) :
    MemCesaro p g :=
  hf.mono fun n ↦ by simpa [Real.norm_of_nonneg (cesaroAbs_nn _ n)] using cesaroAbs_mono h n
theorem memCesaro_add {f g : ℕ → ℝ} (hf : MemCesaro p f) (hg : MemCesaro p g) :
    MemCesaro p (f + g) := (hf.add hg).mono fun n ↦ by
  rw [Real.norm_of_nonneg (cesaroAbs_nn _ n), Pi.add_apply]; exact cesaroAbs_add_le f g n
theorem memCesaro_smul (c : ℝ) {f : ℕ → ℝ} (hf : MemCesaro p f) : MemCesaro p (c • f) :=
  (hf.const_smul |c|).mono fun n ↦ by
    rw [Real.norm_of_nonneg (cesaroAbs_nn _ n), cesaroAbs_smul]; rfl

instance CesaroSeqSpace.instAddCommGroup : AddCommGroup (CesaroSeqSpace p hp) :=
  @Function.Injective.addCommGroup _ (ℕ → ℝ) ⟨fun x y ↦ ⟨x.1 + y.1, memCesaro_add x.2 y.2⟩⟩
    ⟨⟨0, memCesaro_zero⟩⟩
    ⟨fun n x ↦ ⟨n • x.1, Nat.cast_smul_eq_nsmul ℝ n x.1 ▸ memCesaro_smul (n : ℝ) x.2⟩⟩
    ⟨fun x ↦ ⟨-x.1, memCesaro_mono x.2 fun _ ↦ by simp⟩⟩ ⟨fun x y ↦ ⟨x.1 - y.1,
      sub_eq_add_neg x.1 y.1 ▸ memCesaro_add x.2 (memCesaro_mono y.2 fun _ ↦ by simp)⟩⟩
    ⟨fun n x ↦ ⟨n • x.1, Int.cast_smul_eq_zsmul ℝ n x.1 ▸ memCesaro_smul (n : ℝ) x.2⟩⟩
    _ (·.toFun) (fun _ _ h ↦ ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance CesaroSeqSpace.instModule : Module ℝ (CesaroSeqSpace p hp) :=
  @Function.Injective.module ℝ (ℕ → ℝ) _ _ _ _ _ ⟨fun c x ↦ ⟨c • x.1, memCesaro_smul c x.2⟩⟩
    { toFun := (·.toFun), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ ext h) (fun _ _ ↦ rfl)

private def cesaroLp (x : CesaroSeqSpace p hp) : lp (fun _ : ℕ ↦ ℝ) p :=
  ⟨cesaroAbs x, memCesaro_iff.mp x.2⟩
instance CesaroSeqSpace.instNorm : Norm (CesaroSeqSpace p hp) := ⟨fun x ↦
  let _ : Fact (1 ≤ p) := ⟨hp⟩; ‖(⟨cesaroAbs x, memCesaro_iff.mp x.2⟩ : lp (fun _ : ℕ ↦ ℝ) p)‖⟩
private lemma norm_eq_cesaroLp (x : CesaroSeqSpace p hp) : ‖x‖ = ‖cesaroLp x‖ := rfl
private lemma cesaroAbs_le_norm [Fact (1 ≤ p)] (x : CesaroSeqSpace p hp) (k : ℕ) :
    cesaroAbs x k ≤ ‖x‖ := (abs_of_nonneg (cesaroAbs_nn x k)) ▸
  lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (cesaroLp x) k

theorem CesaroSeqSpace.normedSpaceCore : NormedSpace.Core ℝ (CesaroSeqSpace p hp) where
  norm_nonneg x := let _ : Fact (1 ≤ p) := ⟨hp⟩; (norm_eq_cesaroLp x).symm ▸ norm_nonneg _
  norm_smul c x := let _ : Fact (1 ≤ p) := ⟨hp⟩; by
    rw [norm_eq_cesaroLp, norm_eq_cesaroLp, show cesaroLp (c • x) = |c| • cesaroLp x from
      lp.ext (funext fun n ↦ cesaroAbs_smul c x n), norm_smul, Real.norm_of_nonneg (abs_nonneg _),
      Real.norm_eq_abs]
  norm_triangle x y := let _ : Fact (1 ≤ p) := ⟨hp⟩
    (lp.norm_mono (zero_lt_one.trans_le hp).ne' (x := cesaroLp (x + y))
      (y := cesaroLp x + cesaroLp y) fun n ↦ by
        dsimp only [cesaroLp]; rw [lp.coeFn_add, Pi.add_apply]
        change ‖cesaroAbs (x + y) n‖ ≤ ‖cesaroAbs x n + cesaroAbs y n‖
        rw [Real.norm_of_nonneg (cesaroAbs_nn _ n), Real.norm_of_nonneg
          (add_nonneg (cesaroAbs_nn x n) (cesaroAbs_nn y n))]; exact cesaroAbs_add_le x y n).trans
      (norm_add_le _ _)
  norm_eq_zero_iff x := let _ : Fact (1 ≤ p) := ⟨hp⟩
    ⟨fun hx ↦ ext (funext fun k ↦ abs_eq_zero.mp (le_antisymm ((abs_le_mul_cesaroAbs x k).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hx ▸ cesaroAbs_le_norm x k)))
      (abs_nonneg _))), fun hx ↦ by
      subst hx; rw [norm_eq_cesaroLp, show cesaroLp (0 : CesaroSeqSpace p hp) = 0 from
        lp.ext (funext fun n ↦ by simp [cesaroLp, cesaroAbs, show (0 : CesaroSeqSpace p hp).1 = 0
          from rfl]), norm_zero]⟩

instance CesaroSeqSpace.instNormedAddCommGroup : NormedAddCommGroup (CesaroSeqSpace p hp) :=
  .ofCore CesaroSeqSpace.normedSpaceCore
instance CesaroSeqSpace.instNormedSpace : NormedSpace ℝ (CesaroSeqSpace p hp) :=
  .ofCore CesaroSeqSpace.normedSpaceCore

instance CesaroSeqSpace.instCompleteSpace : CompleteSpace (CesaroSeqSpace p hp) := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩; have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine completeSpace_of_seq (·.toFun) (fun _ _ h ↦ ext (funext h)) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun k ↦ ⟨k + 1, by positivity, fun x ↦ (abs_le_mul_cesaroAbs x k).trans
      (mul_le_mul_of_nonneg_left (cesaroAbs_le_norm x k) (by positivity))⟩) fun u z hu hz
        {ε} hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  have hces (k) : Tendsto (fun m ↦ cesaroAbs ((u m).1 - (u n).1) k) atTop
      (𝓝 (cesaroAbs (z - (u n).1) k)) :=
    (tendsto_sum_finset (Finset.range (k + 1)) fun j _ ↦ ((hz j).sub_const _).abs).div_const _
  by_cases hp_top : p = ∞
  · subst hp_top
    have hpt (k) : cesaroAbs (z - (u n).1) k ≤ ε := le_of_tendsto (hces k)
      (eventually_atTop.mpr ⟨N, fun m hm ↦ (cesaroAbs_le_norm (u m - u n) k).trans
        (dist_eq_norm (u m) (u n) ▸ hN m hm n hn).le⟩)
    exact ⟨⟨z - (u n).1, memℓp_infty_iff.mpr ⟨ε, fun _ ⟨k, hk⟩ ↦ hk ▸
      (abs_of_nonneg (cesaroAbs_nn _ k)).trans_le (hpt k)⟩⟩, fun _ ↦ rfl,
      (norm_eq_cesaroLp _).trans_le (lp.norm_le_of_forall_le hε.le fun k ↦ by
        simpa [cesaroLp, Real.norm_of_nonneg (cesaroAbs_nn _ k)] using hpt k)⟩
  · have hp_pos := ENNReal.toReal_pos hp0 hp_top
    have hbd (K) : ∑ k ∈ K, ‖cesaroAbs (z - (u n).1) k‖ ^ p.toReal ≤ ε ^ p.toReal :=
      le_of_tendsto (tendsto_sum_finset K fun k _ ↦ (hces k).norm.rpow_const (.inr hp_pos.le))
        (eventually_atTop.mpr ⟨N, fun m hm ↦ ((Finset.sum_le_sum fun _ _ ↦ rfl.le).trans
          (((lp.memℓp (cesaroLp (u m - u n))).summable hp_pos).sum_le_tsum K (fun _ _ ↦ by
            positivity) |>.trans_eq (lp.norm_rpow_eq_tsum hp_pos _).symm)).trans
          (Real.rpow_le_rpow (norm_nonneg _) ((norm_eq_cesaroLp _).symm.trans_le
            (dist_eq_norm (u m) (u n) ▸ hN m hm n hn).le) hp_pos.le)⟩)
    have hs := summable_of_sum_le (fun _ ↦ by positivity) hbd
    exact ⟨⟨z - (u n).1, (memℓp_gen_iff hp_pos).mpr hs⟩, fun _ ↦ rfl,
      (Real.rpow_le_rpow_iff (norm_nonneg _) hε.le hp_pos).mp <| by
        rw [norm_eq_cesaroLp, lp.norm_rpow_eq_tsum hp_pos]; exact hs.tsum_le_of_sum_le hbd⟩

end CesaroCore

section CesaroKadecKlee

private lemma eq_zero_of_memCesaro_one {f : ℕ → ℝ} (hf : MemCesaro 1 f) (k : ℕ) : f k = 0 := by
  by_contra! hne
  refine Real.not_summable_one_div_natCast ((summable_nat_add_iff (k + 1)).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      ((((memℓp_gen_iff (by simp)).mp hf).comp_injective (add_left_injective k)).mul_left
        |f k|⁻¹))
  rw [Function.comp_apply, ENNReal.toReal_one, Real.rpow_one, Real.norm_of_nonneg
    (cesaroAbs_nn _ _), one_div, ← div_eq_inv_mul, le_div_iff₀ (abs_pos.mpr hne),
    inv_mul_le_iff₀ (by positivity)]
  exact (Finset.single_le_sum (f := fun i ↦ |f i|) (s := Finset.range (m + k + 1)) (a := k)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (by omega))).trans_eq
    (by rw [cesaroAbs]; field_simp; push_cast; ring)

/-- `ces_1` is trivial (`{0}`) (`main.tex` lines 806, 2516). -/
theorem cesaroSeqSpace_one_subsingleton : Subsingleton (CesaroSeqSpace 1 le_rfl) where
  allEq x y := CesaroSeqSpace.ext (funext fun k ↦
    (eq_zero_of_memCesaro_one x.2 k).trans (eq_zero_of_memCesaro_one y.2 k).symm)
/-- No unit coordinate vector belongs to `ces_1`, so `ces_1` is not a Banach sequence space. -/
theorem not_memCesaro_one_single (k : ℕ) : ¬ MemCesaro 1 (Pi.single k (1 : ℝ)) := fun h ↦
  (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using eq_zero_of_memCesaro_one h k)
/-- Trivial space `ces_1 = {0}` satisfies `H(weak)` vacuously. -/
theorem hasKadecKlee_cesaro_one : NormedSpace.HasKadecKlee ℝ (CesaroSeqSpace 1 le_rfl) :=
  let _ := cesaroSeqSpace_one_subsingleton; NormedSpace.hasKadecKlee_iff.mpr fun u x _ _ ↦
    (show u = fun _ ↦ x from funext fun _ ↦ Subsingleton.elim _ _) ▸ tendsto_const_nhds
/-- Trivial space `ces_1 = {0}` satisfies `H(point-wise)` vacuously. -/
theorem hasAbstractKadecKlee_pointwiseTop_cesaro_one :
    HasAbstractKadecKlee (CesaroSeqSpace 1 le_rfl) (pointwiseTop ℕ (CesaroSeqSpace 1 le_rfl)) :=
  let _ := cesaroSeqSpace_one_subsingleton; hasAbstractKadecKlee_iff.mpr fun u x _ _ _ ↦
    (show u = fun _ ↦ x from funext fun _ ↦ Subsingleton.elim _ _) ▸ tendsto_const_nhds

instance CesaroSeqSpace.instIsBanachSequenceSpace (p : ℝ≥0∞) [hp1 : Fact (1 < p)] :
    IsBanachSequenceSpace ℕ (CesaroSeqSpace p hp1.elim.le) where
  ext _ _ h := CesaroSeqSpace.ext (funext h); coe_add _ _ _ := rfl
  coe_smul c x n := smul_eq_mul c (x.1 n)
  mem_finsetIndicator S := by
    classical let f : ℕ → ℝ := (S : Set ℕ).indicator 1
    have hle (n : ℕ) : cesaroAbs f n ≤ (S.card : ℝ) / (n + 1 : ℝ) := div_le_div_of_nonneg_right
      ((Finset.sum_congr rfl (g := fun k ↦ if k ∈ S then (1 : ℝ) else 0) fun k _ ↦ by
        by_cases hk : k ∈ S <;> simp [f, hk]).trans_le <| by
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
      (by positivity)
    refine ⟨⟨f, ?_⟩, fun _ ↦ rfl⟩
    by_cases hp_top : p = ∞
    · subst hp_top; exact memℓp_infty_iff.mpr ⟨S.card, fun _ ⟨n, hn⟩ ↦ hn ▸
        (abs_of_nonneg (cesaroAbs_nn _ n)).trans_le ((hle n).trans (div_le_self (by positivity)
          (by norm_num)))⟩
    · have hp_pos := ENNReal.toReal_pos (zero_lt_one.trans hp1.elim).ne' hp_top
      exact (memℓp_gen_iff hp_pos).mpr (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ (Real.rpow_le_rpow (norm_nonneg _) ((Real.norm_of_nonneg
          (cesaroAbs_nn _ n)).trans_le (hle n)) hp_pos.le).trans_eq (by
            rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]))
        ((((Real.summable_one_div_nat_add_rpow 1 p.toReal).mpr (by
          simpa using (ENNReal.toReal_strict_mono hp_top) hp1.elim)).congr fun n ↦ by
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑n + 1), one_div]).mul_left _))
  solid x y hy := let _ : Fact (1 ≤ p) := ⟨hp1.elim.le⟩
    ⟨⟨y, memCesaro_mono x.2 hy⟩, fun _ ↦ rfl, (norm_eq_cesaroLp _).trans_le
      ((lp.norm_mono (zero_lt_one.trans hp1.elim).ne' (x := cesaroLp ⟨y, memCesaro_mono x.2 hy⟩)
        (y := cesaroLp x) fun n ↦ by
          change ‖cesaroAbs y n‖ ≤ ‖cesaroAbs (x : ℕ → ℝ) n‖
          rw [Real.norm_of_nonneg (cesaroAbs_nn _ n), Real.norm_of_nonneg (cesaroAbs_nn _ n)]
          exact cesaroAbs_mono hy n
        ).trans_eq (norm_eq_cesaroLp x).symm)⟩

private lemma not_isSeqOrderContinuous_cesaro_top_of_eq {p : ℝ≥0∞} [hp1 : Fact (1 < p)]
    (hp_top : p = ∞) : ¬ IsSeqOrderContinuous ℕ (CesaroSeqSpace p hp1.elim.le) := by
  subst hp_top; intro hOC
  let x : CesaroSeqSpace ∞ le_top := ⟨fun _ ↦ 1, memℓp_infty_iff.mpr ⟨1, fun _ ⟨n, hn⟩ ↦
    hn ▸ by simp [cesaroAbs, div_self (by positivity : (n + 1 : ℝ) ≠ 0)]⟩⟩
  let I (m : ℕ) := Finset.Ico (2 ^ m) (2 ^ (m + 1))
  let u (m : ℕ) := seqFinsetIndicator ℕ (CesaroSeqSpace ∞ le_top) (I m)
  refine not_lt_of_ge (ge_of_tendsto ((isSeqOrderContinuous_iff.mp hOC) x u
    (fun m ↦ isSeqNonneg_iff.mpr fun k ↦ by rw [seqFinsetIndicator_apply]; split_ifs <;> norm_num)
    (fun m n hmn ↦ isSeqDisjoint_iff_eq_zero_or_eq_zero.mpr fun k ↦ by
      by_cases hm : k ∈ I m
      · refine .inr ?_; rw [seqFinsetIndicator_apply, ite_eq_right_iff]; intro hn
        rw [Finset.mem_Ico] at hm hn; rcases lt_or_gt_of_ne hmn with h | h <;>
          exact absurd (Nat.pow_le_pow_right two_pos h) (by omega)
      · exact .inl (by simp [u, seqFinsetIndicator_apply, hm]))
    (fun m k ↦ by
      change CoeFun.coe (u m) k ≤ |CoeFun.coe x k|
      rw [seqFinsetIndicator_apply, show |CoeFun.coe x k| = 1 from abs_one]
      split_ifs <;> norm_num))
    (Eventually.of_forall fun m ↦ ?_)) (by norm_num : (0 : ℝ) < 1 / 2)
  have hN1 : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel (Nat.one_le_pow _ _ two_pos)
  have hsum : ∑ k ∈ Finset.range (2 ^ (m + 1) - 1 + 1), |u m k| = (2 ^ m : ℝ) := by
    rw [hN1]; simp_rw [show ∀ k, |u m k| = if k ∈ I m then (1 : ℝ) else 0 from fun k ↦ by
      change |CoeFun.coe (u m) k| = _; rw [seqFinsetIndicator_apply]; split_ifs <;> simp]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun _ hk ↦ Finset.mem_range.mpr
      (Finset.mem_Ico.mp hk).2, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    exact_mod_cast show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [Nat.pow_succ]; omega
  have hle := cesaroAbs_le_norm (u m) (2 ^ (m + 1) - 1)
  rw [cesaroAbs, hsum, show ((2 ^ (m + 1) - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ (m + 1) from by
    exact_mod_cast hN1, pow_succ, div_mul_cancel_left₀ (by positivity)] at hle; linarith

/-- **Table 2, Row 5 (`H(point-wise)` for `ces_p`)** (`main.tex` lines 2421, 2514--2517):
for `1 < p ≤ ∞`, `CesaroSeqSpace p _` has `H(point-wise)` iff `p ≠ ∞`. -/
theorem hasAbstractKadecKlee_pointwiseTop_cesaro_iff {p : ℝ≥0∞} {hp : 1 ≤ p} (hp1 : 1 < p) :
    HasAbstractKadecKlee (CesaroSeqSpace p hp) (pointwiseTop ℕ (CesaroSeqSpace p hp)) ↔
      p ≠ ∞ := by
  let _ : Fact (1 ≤ p) := ⟨hp⟩; let _ : Fact (1 < p) := ⟨hp1⟩
  refine ⟨fun hKK hp_top ↦ not_hasAbstractKadecKlee_pointwise_of_not_oc
      (not_isSeqOrderContinuous_cesaro_top_of_eq hp_top) hKK,
    fun hp_top ↦ hasAbstractKadecKlee_iff.mpr fun u x hu hx hpt ↦ ?_⟩
  let L := lp (fun _ : ℕ ↦ ℝ) p; let R := seqRestrictCLM ℕ L
  let _ : TopologicalSpace (CesaroSeqSpace p hp) := UniformSpace.toTopologicalSpace
  let _ : TopologicalSpace L := UniformSpace.toTopologicalSpace
  rw [tendsto_pointwiseTop_iff] at hpt; refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hL_norm : Tendsto (fun m ↦ cesaroLp (u m)) atTop (𝓝 (cesaroLp x)) :=
    hasAbstractKadecKlee_iff.mp (hasAbstractKadecKlee_pointwiseTop_lp ℕ hp_top)
      (fun m ↦ (norm_eq_cesaroLp (u m)).symm.trans (hu m)) ((norm_eq_cesaroLp x).symm.trans hx)
      (tendsto_pointwiseTop_iff.mpr fun n ↦ ((tendsto_sum_finset (Finset.range (n + 1)) fun k _ ↦
        (continuous_abs.tendsto _).comp (hpt k)).div_const (n + 1 : ℝ)).congr fun _ ↦ rfl)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_seqRestrictCLM_of_antitone_iInter_empty
    (isSeqOrderContinuous_lp ℕ hp_top) (cesaroLp x) (S := fun n ↦ (Finset.range n : Set ℕ)ᶜ)
    (fun _ _ h ↦ Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (Finset.range_mono h)))
    (by rw [← Set.compl_iUnion, Set.iUnion_eq_univ_iff.mpr fun n ↦ ⟨n + 1, by simp⟩,
      Set.compl_univ])) (ε / 6) (by positivity)
  let I : Set ℕ := Finset.range M
  have hx_tail : ‖R Iᶜ (cesaroLp x)‖ < ε / 6 := by
    simpa [I, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hM M le_rfl
  have hhead : Tendsto (fun m ↦ R I (cesaroLp (u m - x))) atTop (𝓝 0) := by
    simp_rw [R, I, seqRestrictCLM_finset_eq_sum,
      show (0 : L) = ∑ n ∈ Finset.range M, (0 : ℝ) • seqSingle ℕ L n by simp]
    refine tendsto_sum_finset _ fun n _ ↦ ((show Tendsto (fun m ↦ cesaroAbs (u m - x) n) atTop
      (𝓝 0) from ?_).smul_const (seqSingle ℕ L n))
    have h0 : Tendsto (fun m ↦ (∑ k ∈ Finset.range (n + 1),
        |CoeFun.coe (u m) k - CoeFun.coe x k|) / (n + 1 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_sum_finset (Finset.range (n + 1)) fun k _ ↦
        ((hpt k).sub_const (CoeFun.coe x k)).abs).div_const (n + 1 : ℝ)
    exact h0.congr fun m ↦ by simp only [cesaroAbs, ← coe_sub (u m) x]; rfl
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hL_norm.eventually (Metric.ball_mem_nhds _
    (by positivity : 0 < ε / 3))).and (hhead.eventually (Metric.ball_mem_nhds 0
    (by positivity : 0 < ε / 3))))
  refine ⟨N, fun m hm ↦ ?_⟩; rw [dist_eq_norm, norm_eq_cesaroLp]
  have htail_le : ‖R Iᶜ (cesaroLp (u m - x))‖ ≤
      ‖cesaroLp (u m) - cesaroLp x‖ + 2 * ‖R Iᶜ (cesaroLp x)‖ := by
    rw [← norm_seqAbs (Γ := ℕ) (E := L) (cesaroLp (u m) - cesaroLp x),
      ← Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← norm_smul]
    refine (norm_le_of_abs_le (Γ := ℕ) fun n ↦ ?_).trans (norm_add_le _ _); classical
    rw [seqRestrictCLM_apply, coe_add, seqAbs_apply, coe_smul, seqRestrictCLM_apply]
    split_ifs with hn; swap; · simp
    have h2 : CoeFun.coe (cesaroLp (u m) - cesaroLp x) n = cesaroAbs (u m) n - cesaroAbs x n :=
      by change (cesaroLp (u m) - cesaroLp x) n = _; rw [lp.coeFn_sub, Pi.sub_apply]; rfl
    have hsub := (sub_eq_add_neg (u m).1 x.1 ▸ cesaroAbs_add_le _ _ n).trans
      (add_le_add le_rfl (cesaroAbs_mono (g := x.1) (fun _ ↦ by simp) n))
    rw [h2, show CoeFun.coe (cesaroLp (u m - x)) n = cesaroAbs (u m - x) n from rfl,
      show CoeFun.coe (cesaroLp x) n = cesaroAbs x n from rfl, abs_of_nonneg (cesaroAbs_nn _ n),
      abs_of_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg two_pos.le (cesaroAbs_nn _ n)))]
    linarith [le_abs_self (cesaroAbs (u m) n - cesaroAbs x n), hsub]
  have hsp : cesaroLp (u m - x) = R I (cesaroLp (u m - x)) + R Iᶜ (cesaroLp (u m - x)) := by
    simpa only [add_apply, ContinuousLinearMap.id_apply] using
      (congrArg (· (cesaroLp (u m - x))) (seqRestrictCLM_add_compl (Γ := ℕ) (E := L) I)).symm
  linarith [norm_add_le (R I (cesaroLp (u m - x))) (R Iᶜ (cesaroLp (u m - x))),
    congrArg norm hsp, htail_le, hx_tail,
    (by simpa [dist_zero_right] using (hN m hm).2 : ‖R I (cesaroLp (u m - x))‖ < ε / 3),
    (by simpa [dist_eq_norm] using (hN m hm).1 : ‖cesaroLp (u m) - cesaroLp x‖ < ε / 3)]

/-- **Table 2, Row 5 (`H(weak)` for `ces_p`)** (`main.tex` lines 2421, 2514--2517):
for `1 < p ≤ ∞`, `CesaroSeqSpace p _` has `H(weak)` iff `p ≠ ∞`. -/
theorem hasKadecKlee_cesaro_iff {p : ℝ≥0∞} {hp : 1 ≤ p} (hp1 : 1 < p) :
    NormedSpace.HasKadecKlee ℝ (CesaroSeqSpace p hp) ↔ p ≠ ∞ := by
  let _ : Fact (1 < p) := ⟨hp1⟩
  exact ⟨fun hKK hp_top ↦ not_hasKadecKlee_of_not_oc
      (not_isSeqOrderContinuous_cesaro_top_of_eq hp_top) hKK,
    fun hp_top ↦ hasKadecKlee_of_pointwise
      ((hasAbstractKadecKlee_pointwiseTop_cesaro_iff hp1).mpr hp_top)⟩

end CesaroKadecKlee

end Papers.arxiv_2411_09430
