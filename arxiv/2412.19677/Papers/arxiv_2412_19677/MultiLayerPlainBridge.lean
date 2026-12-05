module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.MultiLayerRandomDuality
public import Papers.arxiv_2412_19677.LagrangianDuality
public import Papers.arxiv_2412_19677.SaddlePointBridge2Layer
import Papers.arxiv_2412_19677.LiftedRandomDuality
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Unconditional Multi-Layer Plain RDT Saddle-Point Injectivity Bridge

Establishes the unconditional `(d + 2)`-layer plain RDT saddle-point injectivity theorem
`isTypicallyInjectiveByMode_multi_of_rdtObjectiveMulti_pos` (`(eq:3layhrd18)`–`(eq:3layhrd20)` and
Section 3.2) without external convergence or inner-supremum boundedness assumptions.
-/

namespace Papers.arxiv_2412_19677

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Part 1: Dual Projections, Radius Helpers, and Multi-Radius Perturbation -/

private lemma mp_dualMulti_g {d : ℕ} (dims : Fin (d + 3) → ℕ) (l : Fin (d + 2)) :
    MeasurePreserving (fun G : GaussianDualMulti dims ↦ G.1 l) (gaussianDualMultiMeasure dims)
      (Measure.pi fun _ : Fin (dims l.succ) ↦ gaussianReal 0 1) := by
  rw [gaussianDualMultiMeasure_def]; exact (measurePreserving_eval _ l).comp measurePreserving_fst

private lemma mp_dualMulti_h {d : ℕ} (dims : Fin (d + 3) → ℕ) (l : Fin (d + 2)) :
    MeasurePreserving (fun G : GaussianDualMulti dims ↦ G.2 l) (gaussianDualMultiMeasure dims)
      (Measure.pi fun _ : Fin (dims l.castSucc) ↦ gaussianReal 0 1) := by
  rw [gaussianDualMultiMeasure_def]; exact (measurePreserving_eval _ l).comp measurePreserving_snd

private lemma mp_dualMulti_gh {d : ℕ} (dims : Fin (d + 3) → ℕ) (i : Fin (d + 1)) :
    MeasurePreserving (fun G : GaussianDualMulti dims ↦ (G.1 i.castSucc, G.2 i.succ))
      (gaussianDualMultiMeasure dims)
      ((Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (dims i.castSucc.succ) ↦ gaussianReal 0 1)) := by
  rw [gaussianDualMultiMeasure_def]
  exact (measurePreserving_eval _ i.castSucc).prod (measurePreserving_eval _ i.succ)

private lemma prevRadius_pos_of_pos {d : ℕ} {a : Fin (d + 1) → ℝ} (ha : ∀ j, 0 < a j)
    (i : Fin (d + 1)) : 0 < prevRadius a i := by
  cases d with
  | zero => rw [Fin.eq_zero i, prevRadius_zero]; exact one_pos
  | succ _ => refine Fin.cases ?_ ?_ i
              · rw [prevRadius_zero]; exact one_pos
              · intro k; rw [prevRadius_succ]; exact ha k.castSucc

private lemma prevRadius_le_prevRadius {d : ℕ} {a b : Fin (d + 1) → ℝ} (hab : ∀ j, a j ≤ b j)
    (i : Fin (d + 1)) : prevRadius a i ≤ prevRadius b i := by
  cases d with
  | zero => rw [Fin.eq_zero i, prevRadius_zero, prevRadius_zero]
  | succ _ => refine Fin.cases ?_ ?_ i
              · rw [prevRadius_zero, prevRadius_zero]
              · intro k; rw [prevRadius_succ, prevRadius_succ]; exact hab k.castSucc

private lemma prevRadius_succ_of_fin {d : ℕ} (rHid : Fin (d + 1) → ℝ) (k : Fin d) :
    prevRadius rHid k.succ = rHid k.castSucc := by
  cases d with | zero => exact k.elim0 | succ _ => exact prevRadius_succ rHid k

private lemma euclNorm_add_le_multi {k : ℕ} (u v : Fin k → ℝ) :
    euclNorm (u + v) ≤ euclNorm u + euclNorm v := by
  rw [euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, euclNorm_eq_norm_toLp, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma abs_euclNorm_sub_le_multi {k : ℕ} (u v : Fin k → ℝ) :
    |euclNorm u - euclNorm v| ≤ euclNorm (u - v) := by
  have hneg : euclNorm (v - u) = euclNorm (u - v) := by
    rw [show v - u = (-1 : ℝ) • (u - v) from by ext i; simp, euclNorm_smul]; simp
  rw [abs_sub_le_iff]; constructor <;>
    linarith only [sub_le_euclNorm_sub v u, sub_le_euclNorm_sub u v, hneg]

private lemma euclNorm_sub_pert_le {k : ℕ} (v z z' : Fin k → ℝ) :
    euclNorm (fun a ↦ v a - z' a) ≤ euclNorm (fun a ↦ v a - z a) + euclNorm (z' - z) := by
  have h := (show (fun a ↦ v a - z' a) = (v - z) + (-(1 : ℝ) • (z' - z)) from by ext a; simp) ▸
    euclNorm_add_le_multi (v - z) (-(1 : ℝ) • (z' - z))
  rwa [euclNorm_smul, abs_neg, abs_one, one_mul] at h

private lemma euclNorm_sub_idx_eq {ι : Type*} {n : ι → ℕ} {i j : ι} (h : i = j)
    (u v : (k : ι) → Fin (n k) → ℝ) (c : ℝ) :
    euclNorm (fun a ↦ c * u i a - v i a) = euclNorm (fun a ↦ c * u j a - v j a) := by
  subst h; rfl

private lemma euclNorm_le_of_sum_sq_div_sub_one_lt {k : ℕ} {x : Fin k → ℝ} {m_r ε B : ℝ}
    (hm : 0 < m_r) (hB : 0 ≤ B) (hlt : |(∑ a : Fin k, x a ^ 2) / m_r - 1| < ε)
    (hmB : (1 + ε) * m_r ≤ B ^ 2) : euclNorm x ≤ B := by
  have h1 := (abs_lt.mp hlt).2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hm] at h1
  exact le_of_pow_le_pow_left₀ two_ne_zero hB (by rw [euclNorm_sq]; linarith only [h1, hmB])

private lemma rdtMulti_perturbation_gap {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (G : GaussianDualMulti dims) (z : (j : Fin (d + 2)) → Fin (dims j.succ) → ℝ)
    (z' : (i : Fin (d + 1)) → Fin (dims i.castSucc.succ) → ℝ) (rHid δ Bh Bg : Fin (d + 1) → ℝ)
    {s : ℝ} (hs : 0 < s) (hzrv : ∀ i, euclNorm (reluVec (z' i)) = rHid i * s ^ (i.val + 1))
    (hzd : ∀ i, euclNorm (z' i - z i.castSucc) ≤ 4 * δ i * s ^ (i.val + 1))
    (hrvd : ∀ i, euclNorm (reluVec (z' i) - reluVec (z i.castSucc)) ≤ 2 * δ i * s ^ (i.val + 1))
    (hhn : ∀ i, euclNorm (G.2 i.succ) ≤ Bh i * s) (hgn : ∀ i, euclNorm (G.1 i.succ) ≤ Bg i * s) :
    ((∑ i : Fin (d + 1), (s⁻¹) ^ i.val * euclNorm (fun a ↦ (prevRadius rHid i * s ^ i.val) *
        G.1 i.castSucc a - z' i a)) + (s⁻¹) ^ (d + 1) * euclNorm (fun a ↦ (rHid (Fin.last d) *
        s ^ (d + 1)) * G.1 (Fin.last (d + 1)) a - z (Fin.last (d + 1)) a) - euclNorm (G.2 0) +
      ∑ i : Fin (d + 1), (s⁻¹) ^ (i.val + 1) * ∑ a, relu (z' i a) * G.2 i.succ a) -
    (euclNorm (fun a ↦ G.1 0 a - z 0 a) - euclNorm (G.2 0) + (∑ j : Fin (d + 1), (s⁻¹) ^
        (j.val + 1) * euclNorm (fun a ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ a -
        z j.succ a)) + ∑ j : Fin (d + 1), (s⁻¹) ^ (j.val + 1) * ∑ a, relu (z j.castSucc a) *
        G.2 j.succ a) ≤ (∑ i : Fin (d + 1), (4 + 2 * Bh i + 2 * Bg i) * δ i) * s := by
  have hδ (i) : 0 ≤ δ i := by
    nlinarith only [(euclNorm_nonneg _).trans (hrvd i), pow_pos hs (i.val + 1)]
  have htri (i : Fin (d + 1)) : (s⁻¹) ^ i.val * euclNorm (fun a ↦ (prevRadius rHid i * s ^ i.val) *
      G.1 i.castSucc a - z' i a) - (s⁻¹) ^ i.val * euclNorm (fun a ↦ (prevRadius rHid i *
      s ^ i.val) * G.1 i.castSucc a - z i.castSucc a) ≤ 4 * δ i * s := by
    have h1 := mul_le_mul_of_nonneg_left (euclNorm_sub_pert_le (fun a ↦ (prevRadius rHid i *
      s ^ i.val) * G.1 i.castSucc a) (z i.castSucc) (z' i)) (by positivity : 0 ≤ (s⁻¹) ^ i.val)
    have h2 : (s⁻¹) ^ i.val * euclNorm (z' i - z i.castSucc) ≤ 4 * δ i * s :=
      (mul_le_mul_of_nonneg_left (hzd i) (by positivity)).trans_eq
        (by rw [pow_succ, inv_pow]; field_simp [hs.ne'])
    linarith only [h1, h2]
  have hrv_gap (i : Fin (d + 1)) : (s⁻¹) ^ (i.val + 1) * (euclNorm (fun a ↦ (rHid i *
      s ^ (i.val + 1)) * G.1 i.succ a - z i.succ a) - euclNorm (fun a ↦ euclNorm (reluVec
      (z i.castSucc)) * G.1 i.succ a - z i.succ a)) ≤ 2 * Bg i * δ i * s := by
    have hrew : (fun a ↦ (rHid i * s ^ (i.val + 1)) * G.1 i.succ a - z i.succ a) = (fun a ↦
        euclNorm (reluVec (z i.castSucc)) * G.1 i.succ a - z i.succ a) + (euclNorm (reluVec (z' i))
        - euclNorm (reluVec (z i.castSucc))) • G.1 i.succ := by
      ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzrv i]; ring
    have hadd := hrew ▸ euclNorm_add_le_multi _ _; rw [euclNorm_smul] at hadd
    have hprod := mul_le_mul ((abs_euclNorm_sub_le_multi _ _).trans (hrvd i)) (hgn i)
      (euclNorm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (hδ i)) (pow_nonneg hs.le _))
    exact (mul_le_mul_of_nonneg_left (by linarith only [hadd, hprod] : euclNorm (fun a ↦ (rHid i *
      s ^ (i.val + 1)) * G.1 i.succ a - z i.succ a) - euclNorm (fun a ↦ euclNorm (reluVec
      (z i.castSucc)) * G.1 i.succ a - z i.succ a) ≤ 2 * δ i * s ^ (i.val + 1) * (Bg i * s))
      (by positivity)).trans_eq (by rw [inv_pow]; field_simp [hs.ne'])
  have htri0 := htri 0; have hidx0 := euclNorm_sub_idx_eq (n := fun l : Fin (d + 2) ↦ dims l.succ)
    (Fin.castSucc_zero (n := d + 1)) G.1 z 1
  simp only [Fin.val_zero, pow_zero, one_mul, prevRadius_zero] at htri0 hidx0
  have hmid (k : Fin d) : (s⁻¹) ^ (k.val + 1) * euclNorm (fun a ↦ (prevRadius rHid k.succ *
      s ^ (k.val + 1)) * G.1 k.succ.castSucc a - z' k.succ a) - (s⁻¹) ^ (k.val + 1) *
      euclNorm (fun a ↦ euclNorm (reluVec (z k.castSucc.castSucc)) * G.1 k.castSucc.succ a -
        z k.castSucc.succ a) ≤ 2 * Bg k.castSucc * δ k.castSucc * s + 4 * δ k.succ * s := by
    have htk := htri k.succ; rw [prevRadius_succ_of_fin rHid k] at htk
    have hidx := euclNorm_sub_idx_eq (n := fun l : Fin (d + 2) ↦ dims l.succ)
      (Fin.castSucc_succ k) G.1 z (rHid k.castSucc * s ^ (k.val + 1))
    have hrg := hrv_gap k.castSucc; simp only [Fin.val_succ, Fin.val_castSucc] at htk hrg
    rw [← hidx] at hrg; rw [prevRadius_succ_of_fin rHid k]; linarith only [htk, hrg]
  have h_h_gap (i : Fin (d + 1)) : (s⁻¹) ^ (i.val + 1) * (∑ a : Fin (dims i.castSucc.succ),
      relu (z' i a) * G.2 i.succ a - ∑ a, relu (z i.castSucc a) * G.2 i.succ a) ≤
      2 * Bh i * δ i * s := by
    have hsub : ∑ a, relu (z' i a) * G.2 i.succ a - ∑ a, relu (z i.castSucc a) * G.2 i.succ a =
        ∑ a, (reluVec (z' i) - reluVec (z i.castSucc)) a * G.2 i.succ a := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by
        simp only [Pi.sub_apply, TauCeti.Probability.reluVec_apply]; ring
    have hcs := (le_abs_self _).trans ((abs_sum_mul_le_euclNorm _ _).trans (mul_le_mul (hrvd i)
      (hhn i) (euclNorm_nonneg _) (mul_nonneg (mul_nonneg zero_le_two (hδ i))
        (pow_nonneg hs.le _))))
    exact (hsub ▸ mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
      (by rw [inv_pow]; field_simp [hs.ne'])
  have hsum_norm : ((∑ i : Fin (d + 1), (s⁻¹) ^ i.val * euclNorm (fun a ↦ (prevRadius rHid i *
      s ^ i.val) * G.1 i.castSucc a - z' i a)) + (s⁻¹) ^ (d + 1) * euclNorm (fun a ↦
      (rHid (Fin.last d) * s ^ (d + 1)) * G.1 (Fin.last (d + 1)) a - z (Fin.last (d + 1)) a)) -
      (euclNorm (fun a ↦ G.1 0 a - z 0 a) + ∑ j : Fin (d + 1), (s⁻¹) ^ (j.val + 1) *
      euclNorm (fun a ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ a - z j.succ a)) ≤
      (∑ i : Fin (d + 1), (4 * δ i + 2 * Bg i * δ i)) * s := by
    rw [Fin.sum_univ_succ (f := fun i : Fin (d + 1) ↦ (s⁻¹) ^ i.val * euclNorm (fun a ↦
        (prevRadius rHid i * s ^ i.val) * G.1 i.castSucc a - z' i a)), Fin.sum_univ_castSucc
      (f := fun j : Fin (d + 1) ↦ (s⁻¹) ^ (j.val + 1) * euclNorm (fun a ↦ euclNorm (reluVec
        (z j.castSucc)) * G.1 j.succ a - z j.succ a))]
    simp only [Fin.val_zero, pow_zero, one_mul, prevRadius_zero, Fin.val_succ, Fin.val_castSucc,
      Fin.val_last, Fin.succ_last]
    have hmid_sum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hmid k
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hmid_sum
    have hlast := hrv_gap (Fin.last d); simp only [Fin.val_last, Fin.succ_last] at hlast
    have hrhs : (∑ i : Fin (d + 1), (4 * δ i + 2 * Bg i * δ i)) * s = (4 * δ 0 * s + ∑ k : Fin d,
        4 * δ k.succ * s) + ((∑ k : Fin d, 2 * Bg k.castSucc * δ k.castSucc * s) + 2 *
        Bg (Fin.last d) * δ (Fin.last d) * s) := by
      rw [Finset.sum_add_distrib, Fin.sum_univ_succ (f := fun i : Fin (d + 1) ↦ 4 * δ i),
        Fin.sum_univ_castSucc (f := fun i : Fin (d + 1) ↦ 2 * Bg i * δ i)]
      simp_rw [add_mul, Finset.sum_mul]
    linarith only [htri0, hidx0, hmid_sum, hlast, hrhs]
  have hsum_h : (∑ i : Fin (d + 1), (s⁻¹) ^ (i.val + 1) * ∑ a, relu (z' i a) * G.2 i.succ a) -
      (∑ j : Fin (d + 1), (s⁻¹) ^ (j.val + 1) * ∑ a, relu (z j.castSucc a) * G.2 j.succ a) ≤
      (∑ i : Fin (d + 1), 2 * Bh i * δ i) * s := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by simpa only [mul_sub] using h_h_gap i
  have hsum_all : (∑ i : Fin (d + 1), (4 + 2 * Bh i + 2 * Bg i) * δ i) * s = (∑ i : Fin (d + 1),
      (4 * δ i + 2 * Bg i * δ i)) * s + (∑ i : Fin (d + 1), 2 * Bh i * δ i) * s := by
    rw [← add_mul, ← Finset.sum_add_distrib]
    exact congrArg (· * s) (Finset.sum_congr rfl fun i _ ↦ by ring)
  linarith only [hsum_norm, hsum_h, hsum_all]

/-! ### Part 2: Uniform Multi-Layer Cell Bounds and Good-Dual `fRdMultiBall` Bound -/

private lemma secant_mul_le {g N D δg : ℝ} (hg : 0 < g) (hD : 0 < D)
    (hk : g + (N / D) ^ 2 / (4 * g) - δg / 4 ≤ N / D) :
    (g - δg / 4) * D + N ^ 2 / (4 * g * D) ≤ N := by
  have h1 : (N / D) ^ 2 / (4 * g) * D = N ^ 2 / (4 * g * D) := by field_simp [hD.ne', hg.ne']
  nlinarith only [mul_le_mul_of_nonneg_right hk hD.le, h1, div_mul_cancel₀ N hD.ne']

private lemma rdtMulti_hidden_cell {d : ℕ} {dims : Fin (d + 3) → ℕ} (n : ℕ) (hn_pos : (0 : ℝ) < n)
    (hm_pos : ∀ j, 0 < (dims j : ℝ)) (G : GaussianDualMulti dims)
    (z' : (i : Fin (d + 1)) → Fin (dims i.castSucc.succ) → ℝ)
    {rHid gHid γHid αHid : Fin (d + 1) → ℝ} {δg tol : ℝ} (i : Fin (d + 1))
    (hr : ∀ k, 0 < rHid k) (hg : 0 < gHid i) (hden : 0 < 1 + 4 * γHid i * gHid i)
    (hrz : euclNorm (reluVec (z' i)) = rHid i * √(n : ℝ) ^ (i.val + 1))
    (hk : gHid i + (((√(n : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦ (prevRadius rHid i *
        √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a)) / (prevRadius rHid i * √(n : ℝ))) ^ 2 /
        (4 * gHid i) - δg / 4 ≤ ((√(n : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦ (prevRadius rHid i *
        √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a)) / (prevRadius rHid i * √(n : ℝ)))
    (h_fq1 : prevRadius rHid i * αHid i * fq1 (gHid i) (γHid i) - tol ≤ prevRadius rHid i *
      ((dims i.castSucc.succ : ℝ) / n) * ((∑ a : Fin (dims i.castSucc.succ), fq1Bar
        (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i)) / (dims i.castSucc.succ : ℝ))) :
    prevRadius rHid i * (gHid i + αHid i * fq1 (gHid i) (γHid i) - γHid i * rHid i ^ 2 /
        prevRadius rHid i ^ 2 - δg / 4) * √(n : ℝ) - tol * √(n : ℝ) ≤ (√(n : ℝ))⁻¹ ^ i.val *
      euclNorm (fun a ↦ (prevRadius rHid i * √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a) +
      (√(n : ℝ))⁻¹ ^ (i.val + 1) * ∑ a, relu (z' i a) * G.2 i.succ a := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hp : 0 < prevRadius rHid i := prevRadius_pos_of_pos hr i
  let N_i := (√(n : ℝ))⁻¹ ^ i.val *
    euclNorm (fun a ↦ (prevRadius rHid i * √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a)
  let w : Fin (dims i.castSucc.succ) → ℝ := fun a ↦ z' i a / (prevRadius rHid i * √(n : ℝ) ^ i.val)
  have hnorm_sc : prevRadius rHid i * (gHid i - δg / 4) * √(n : ℝ) +
      N_i ^ 2 / (4 * gHid i * prevRadius rHid i * √(n : ℝ)) ≤ N_i := by
    have h1 := secant_mul_le hg (mul_pos hp hsn) hk
    dsimp only [N_i]; rw [mul_assoc (4 * gHid i) (prevRadius rHid i) √(n : ℝ)]
    linarith only [h1, show prevRadius rHid i * (gHid i - δg / 4) * √(n : ℝ) =
      (gHid i - δg / 4) * (prevRadius rHid i * √(n : ℝ)) by ring]
  have hN_sq : N_i ^ 2 = prevRadius rHid i ^ 2 * ∑ a, (G.1 i.castSucc a - w a) ^ 2 := by
    dsimp [N_i, w]; rw [mul_pow, euclNorm_sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_pow, show (√(n : ℝ))⁻¹ ^ i.val * (prevRadius rHid i * √(n : ℝ) ^ i.val *
        G.1 i.castSucc a - z' i a) = prevRadius rHid i * (G.1 i.castSucc a - w a) by
      dsimp [w]; rw [inv_pow]; field_simp [hp.ne', hsn.ne'], mul_pow]
  have hrelu_w (a : Fin (dims i.castSucc.succ)) :
      relu (w a) = relu (z' i a) / (prevRadius rHid i * √(n : ℝ) ^ i.val) := by
    simp only [w, relu_def, div_eq_mul_inv]
    rw [max_mul_of_nonneg _ _ (inv_nonneg.mpr (mul_pos hp (pow_pos hsn _)).le), zero_mul]
  have hrz_w : ∑ a, relu (w a) ^ 2 = (rHid i ^ 2 / prevRadius rHid i ^ 2) * (n : ℝ) := by
    have hz : ∑ a, relu (z' i a) ^ 2 = rHid i ^ 2 * √(n : ℝ) ^ (2 * (i.val + 1)) := by
      have heq : ∑ a, relu (z' i a) ^ 2 = euclNorm (reluVec (z' i)) ^ 2 := by
        rw [euclNorm_sq]; exact Finset.sum_congr rfl fun a _ ↦ by
          rw [TauCeti.Probability.reluVec_apply]
      rw [heq, hrz, mul_pow, ← pow_mul, mul_comm (i.val + 1) 2]
    simp_rw [hrelu_w, div_pow, ← Finset.sum_div, hz, mul_pow]
    rw [show 2 * (i.val + 1) = 2 * i.val + 2 by ring, pow_add, pow_two, ← pow_mul,
      mul_comm i.val 2, Real.sq_sqrt hn_pos.le]; field_simp [hp.ne', hsn.ne']
  have hsum_fq1 := Finset.sum_le_sum (s := Finset.univ) fun a _ ↦
    fq1Bar_le_fq1InnerObj (g₁ := G.1 i.castSucc a) (h₂ := G.2 i.succ a) hg hden (w a)
  have hsum_eq : (prevRadius rHid i / √(n : ℝ)) * ∑ a : Fin (dims i.castSucc.succ),
      fq1InnerObj (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i) (w a) = N_i ^ 2 /
        (4 * gHid i * prevRadius rHid i * √(n : ℝ)) + (√(n : ℝ))⁻¹ ^ (i.val + 1) * ∑ a,
        relu (z' i a) * G.2 i.succ a + prevRadius rHid i * (γHid i * rHid i ^ 2 /
        prevRadius rHid i ^ 2) * √(n : ℝ) := by
    simp_rw [fq1InnerObj_def, Finset.sum_add_distrib, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · rw [hN_sq, ← Finset.sum_div]; field_simp [hp.ne', hsn.ne', hg.ne']
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hrelu_w, pow_succ, inv_pow]; field_simp [hp.ne', hsn.ne']
    · rw [← Finset.mul_sum, hrz_w]; field_simp [hp.ne', hsn.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
  have hS1_eq : (prevRadius rHid i / √(n : ℝ)) * ∑ a : Fin (dims i.castSucc.succ), fq1Bar
      (G.1 i.castSucc a) (G.2 i.succ a) (gHid i) (γHid i) = (prevRadius rHid i * ((dims
      i.castSucc.succ : ℝ) / n) * ((∑ a, fq1Bar (G.1 i.castSucc a) (G.2 i.succ a) (gHid i)
        (γHid i)) / (dims i.castSucc.succ : ℝ))) * √(n : ℝ) := by
    field_simp [hsn.ne', hn_pos.ne', (hm_pos i.castSucc.succ).ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  change _ ≤ N_i + (√(n : ℝ))⁻¹ ^ (i.val + 1) * ∑ a, relu (z' i a) * G.2 i.succ a
  linarith only [hnorm_sc, mul_le_mul_of_nonneg_left hsum_fq1 (div_nonneg hp.le hsn.le),
    hsum_eq, hS1_eq, mul_le_mul_of_nonneg_right h_fq1 hsn.le, show prevRadius rHid i * (gHid i +
      αHid i * fq1 (gHid i) (γHid i) - γHid i * rHid i ^ 2 / prevRadius rHid i ^ 2 - δg / 4) *
      √(n : ℝ) - tol * √(n : ℝ) = (prevRadius rHid i * (gHid i - δg / 4) * √(n : ℝ) -
      prevRadius rHid i * (γHid i * rHid i ^ 2 / prevRadius rHid i ^ 2) * √(n : ℝ)) +
      (prevRadius rHid i * αHid i * fq1 (gHid i) (γHid i) - tol) * √(n : ℝ) by ring]

private lemma rdtMulti_last_cell (mode : InjectivityMode) {d : ℕ} {dims : Fin (d + 3) → ℕ}
    (n : ℕ) (hn_pos : (0 : ℝ) < n) (hm0_cast : (dims 0 : ℝ) = n)
    (hmLast_pos : 0 < (dims (Fin.last (d + 2)) : ℝ)) (G : GaussianDualMulti dims)
    (t : Fin (dims (Fin.last (d + 2))) → ℝ) {rLast gLast ν αLast δg tol : ℝ} (hr : 0 < rLast)
    (hg : 0 < gLast) (hν : 0 ≤ ν) (ht_inj : fInj mode (dims 0) t < 0)
    (hk : gLast + (((√(n : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦ (rLast * √(n : ℝ) ^ (d + 1)) *
        G.1 (Fin.last (d + 1)) j - t j)) / √(n : ℝ)) ^ 2 / (4 * gLast) - δg / 4 ≤
      ((√(n : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦ (rLast * √(n : ℝ) ^ (d + 1)) *
        G.1 (Fin.last (d + 1)) j - t j)) / √(n : ℝ))
    (h_fq2 : αLast * (rLast ^ 2 * fq2 (4 * gLast * ν / rLast ^ 2)) / (4 * gLast) - ν * (2 *
        (mode.threshold 1 : ℝ) - αLast) - tol ≤ (dims (Fin.last (d + 2)) : ℝ) / n * (rLast ^ 2 /
      (4 * gLast)) * ((∑ j : Fin (dims (Fin.last (d + 2))), (G.1 (Fin.last (d + 1)) j ^ 2 +
        fq2Bar (G.1 (Fin.last (d + 1)) j) (4 * gLast * ν / rLast ^ 2))) /
        (dims (Fin.last (d + 2)) : ℝ)) - ν * (2 * (mode.threshold 1 : ℝ) -
        (dims (Fin.last (d + 2)) : ℝ) / n)) :
    (gLast + αLast * (rLast ^ 2 * fq2 (4 * gLast * ν / rLast ^ 2)) / (4 * gLast) - ν *
        (2 * (mode.threshold 1 : ℝ) - αLast) - δg / 4) * √(n : ℝ) - tol * √(n : ℝ) ≤
      (√(n : ℝ))⁻¹ ^ (d + 1) *
        euclNorm (fun j ↦ (rLast * √(n : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - t j) := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let N_L := (√(n : ℝ))⁻¹ ^ (d + 1) *
    euclNorm (fun j ↦ (rLast * √(n : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - t j)
  let ν₁ := 4 * gLast * ν / rLast ^ 2
  have hν₁ : 0 ≤ ν₁ := by dsimp [ν₁]; positivity
  let S₂ := (dims (Fin.last (d + 2)) : ℝ) / n * (rLast ^ 2 / (4 * gLast)) * ((∑ j, (G.1
    (Fin.last (d + 1)) j ^ 2 + fq2Bar (G.1 (Fin.last (d + 1)) j) ν₁)) /
    (dims (Fin.last (d + 2)) : ℝ)) - ν * (2 * (mode.threshold 1 : ℝ) -
    (dims (Fin.last (d + 2)) : ℝ) / n)
  let v : Fin (dims (Fin.last (d + 2))) → ℝ := fun j ↦ t j / (rLast * √(n : ℝ) ^ (d + 1))
  have hN_sq : N_L ^ 2 = rLast ^ 2 * ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 := by
    dsimp [N_L, v]; rw [mul_pow, euclNorm_sq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_pow, show (√(n : ℝ))⁻¹ ^ (d + 1) * (rLast * √(n : ℝ) ^ (d + 1) *
        G.1 (Fin.last (d + 1)) j - t j) = rLast * (G.1 (Fin.last (d + 1)) j - v j) by
      dsimp [v]; rw [inv_pow]; field_simp [hr.ne', hsn.ne'], mul_pow]
  have hnorm_sc : (gLast - δg / 4) * √(n : ℝ) + (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
      ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 ≤ N_L := by
    have h2 : N_L ^ 2 / (4 * gLast * √(n : ℝ)) = (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
        ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 := by rw [hN_sq]; field_simp [hsn.ne', hg.ne']
    linarith only [secant_mul_le hg hsn hk, h2]
  have hinj_le : (activeSupportCard t : ℝ) ≤ (mode.threshold 1 : ℝ) * n := by
    have hfi' : (activeSupportCard t : ℝ) ≤ (mode.threshold (dims 0) : ℝ) := by
      exact_mod_cast ((fInj_lt_zero_iff mode (dims 0) t).mp ht_inj).le
    rwa [mode_threshold_cast_eq_bridge mode (dims 0), hm0_cast] at hfi'
  have hcard :=
    activeSupportCard_eq_half_sum_one_add_posSignInd t (mul_pos hr (pow_pos hsn (d + 1)))
  have hν_nonpos : (2 * ν / √(n : ℝ)) * ((1 / 2) * (∑ j : Fin (dims (Fin.last (d + 2))),
      (1 + posSignInd (v j))) - (mode.threshold 1 : ℝ) * n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith only [hν]) hsn.le)
      (by linarith only [hinj_le, hcard])
  have hsum_fq2 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
    add_fq2Bar_le_sq_add_mul_posSignInd (G.1 (Fin.last (d + 1)) j) hν₁ (v j)
  have hcoef : (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) * ν₁ = ν / √(n : ℝ) := by
    dsimp [ν₁]; field_simp [hsn.ne', hg.ne', hr.ne']
  have hsum_eq : (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) * ∑ j, ((G.1 (Fin.last (d + 1)) j -
      v j) ^ 2 + ν₁ * posSignInd (v j)) = (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
      ∑ j, (G.1 (Fin.last (d + 1)) j - v j) ^ 2 + (ν / √(n : ℝ)) * ∑ j, posSignInd (v j) := by
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, ← mul_assoc, hcoef]; rfl
  have hconst_eq : (2 * ν / √(n : ℝ)) * ((1 / 2) * (∑ j : Fin (dims (Fin.last (d + 2))),
      (1 + posSignInd (v j))) - (mode.threshold 1 : ℝ) * n) = -(ν * (2 * (mode.threshold 1 : ℝ) -
      (dims (Fin.last (d + 2)) : ℝ) / n) * √(n : ℝ)) + (ν / √(n : ℝ)) *
      ∑ j : Fin (dims (Fin.last (d + 2))), posSignInd (v j) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; field_simp [hsn.ne', hn_pos.ne']; ring_nf
    rw [Real.sq_sqrt hn_pos.le]; ring_nf
  have hS2_eq : S₂ * √(n : ℝ) = (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
      ∑ j, (G.1 (Fin.last (d + 1)) j ^ 2 + fq2Bar (G.1 (Fin.last (d + 1)) j) ν₁) -
      ν * (2 * (mode.threshold 1 : ℝ) - (dims (Fin.last (d + 2)) : ℝ) / n) * √(n : ℝ) := by
    dsimp [S₂]; field_simp [hsn.ne', hn_pos.ne', hmLast_pos.ne', hg.ne']
    rw [Real.sq_sqrt hn_pos.le]; ring
  have h1 := (mul_le_mul_of_nonneg_left hsum_fq2
    (by positivity : 0 ≤ (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)))).trans_eq hsum_eq
  have h2 : (ν / √(n : ℝ)) * ∑ j, posSignInd (v j) ≤
      ν * (2 * (mode.threshold 1 : ℝ) - (dims (Fin.last (d + 2)) : ℝ) / n) * √(n : ℝ) := by
    linarith only [hν_nonpos, hconst_eq]
  have hS2_le : S₂ * √(n : ℝ) ≤ (√(n : ℝ))⁻¹ * (rLast ^ 2 / (4 * gLast)) *
      ∑ j : Fin (dims (Fin.last (d + 2))), (G.1 (Fin.last (d + 1)) j - v j) ^ 2 := by
    rw [hS2_eq, sub_le_iff_le_add]; exact h1.trans (add_le_add le_rfl h2)
  have hC_cell : (gLast - δg / 4 + S₂) * √(n : ℝ) ≤ N_L :=
    ((add_mul _ _ _).trans_le (add_le_add le_rfl hS2_le)).trans hnorm_sc
  have h_le : (gLast - δg / 4 + (αLast * (rLast ^ 2 * fq2 (4 * gLast * ν / rLast ^ 2)) /
      (4 * gLast) - ν * (2 * (mode.threshold 1 : ℝ) - αLast) - tol)) * √(n : ℝ) ≤ N_L :=
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl h_fq2) hsn.le).trans hC_cell
  simpa only [show (gLast + αLast * (rLast ^ 2 * fq2 (4 * gLast * ν / rLast ^ 2)) / (4 * gLast) -
    ν * (2 * (mode.threshold 1 : ℝ) - αLast) - δg / 4) * √(n : ℝ) - tol * √(n : ℝ) =
    (gLast - δg / 4 + (αLast * (rLast ^ 2 * fq2 (4 * gLast * ν / rLast ^ 2)) / (4 * gLast) -
      ν * (2 * (mode.threshold 1 : ℝ) - αLast) - tol)) * √(n : ℝ) by ring] using h_le

private lemma fRdMultiBall_ge_half_of_goodDual (mode : InjectivityMode) {d : ℕ}
    {dims : Fin (d + 3) → ℕ} [∀ j, NeZero (dims j)] (n : ℕ) (hn_pos : (0 : ℝ) < n)
    (hm0 : (dims 0 : ℝ) = n) {αHid : Fin (d + 1) → ℝ} {αLast : ℝ} {R : Fin (d + 2) → ℝ}
    (hR_pos : ∀ j, 0 < R j) {φ : ℝ} (hφ : 0 < φ) {Bh Bg δ : Fin (d + 1) → ℝ}
    (hBh : ∀ i, 0 < Bh i) (hδ : ∀ i, 0 < δ i) (h2δ : ∀ i, 2 * δ i < R i.castSucc)
    (hmbig : ∀ i, (R i.castSucc / δ i) ^ 2 ≤ (dims i.castSucc.succ : ℝ))
    (hδ_err : (∑ i : Fin (d + 1), (4 + 2 * Bh i + 2 * Bg i) * δ i) ≤ φ / 16) {N : ℕ} [NeZero N]
    (rGrid : (i : Fin (d + 1)) → Fin ⌊R i.castSucc / δ i⌋₊ → ℝ)
    (hrGrid : ∀ i (k : Fin ⌊R i.castSucc / δ i⌋₊), rGrid i k = ((k.val : ℝ) + 1) * δ i)
    (hr_ge : ∀ i k, δ i ≤ rGrid i k) (hr_le : ∀ i k, rGrid i k ≤ R i.castSucc)
    {δg rMin M : ℝ} (hδg : 0 < δg) (hrMin : 0 < rMin) (hM : 0 < M)
    (hrMin_le : ∀ i, rMin ≤ prevRadius δ i)
    (hM_ge : 1 + φ / 32 + (∑ i : Fin (d + 1), R i.castSucc * Bh i) + 5 * φ / 8 ≤ M)
    (hM_div : (1 + φ / 32 + (∑ i : Fin (d + 1), R i.castSucc * Bh i) + 5 * φ / 8) /
      min 1 rMin ≤ M) (hM_le : M ≤ (N : ℝ) * δg)
    (hδg_bnd : (1 + ∑ i : Fin (d + 1), prevRadius (fun j ↦ R j.castSucc) i) * (δg / 4) ≤ φ / 32)
    {νMap : (((i : Fin (d + 1)) → Fin ⌊R i.castSucc / δ i⌋₊) × ((i : Fin (d + 1)) → Fin N) ×
      Fin N) → ℝ} {γMap : (((i : Fin (d + 1)) → Fin ⌊R i.castSucc / δ i⌋₊) ×
      ((i : Fin (d + 1)) → Fin N) × Fin N) → Fin (d + 1) → ℝ} (hν_nn : ∀ p, 0 ≤ νMap p)
    (hden_pos : ∀ p i, 0 < 1 + 4 * γMap p i * gridGamma δg (p.2.1 i))
    (hkern_ge : ∀ p, 7 * φ / 8 ≤ rdtKernelMulti mode αHid αLast (fun i ↦ rGrid i (p.1 i))
      (fun i ↦ gridGamma δg (p.2.1 i)) (gridGamma δg p.2.2) (νMap p) (γMap p))
    (G : GaussianDualMulti dims) (h_h0_norm : euclNorm (G.2 0) ≤ (1 + φ / 32) * √(n : ℝ))
    (h_h_norm : ∀ i, euclNorm (G.2 i.succ) ≤ Bh i * √(n : ℝ))
    (h_g_norm : ∀ i, euclNorm (G.1 i.succ) ≤ Bg i * √(n : ℝ))
    (h_fq1 : ∀ p i, prevRadius (fun j ↦ rGrid j (p.1 j)) i * αHid i * fq1 (gridGamma δg
        (p.2.1 i)) (γMap p i) - φ / (32 * (d + 2 : ℝ)) ≤ prevRadius (fun j ↦ rGrid j (p.1 j)) i *
      ((dims i.castSucc.succ : ℝ) / n) * ((∑ a : Fin (dims i.castSucc.succ), fq1Bar
        (G.1 i.castSucc a) (G.2 i.succ a) (gridGamma δg (p.2.1 i)) (γMap p i)) /
        (dims i.castSucc.succ : ℝ)))
    (h_fq2 : ∀ p, αLast * (rGrid (Fin.last d) (p.1 (Fin.last d)) ^ 2 * fq2 (4 * gridGamma δg p.2.2 *
        νMap p / rGrid (Fin.last d) (p.1 (Fin.last d)) ^ 2)) / (4 * gridGamma δg p.2.2) - νMap p *
      (2 * (mode.threshold 1 : ℝ) - αLast) - φ / (32 * (d + 2 : ℝ)) ≤
      (dims (Fin.last (d + 2)) : ℝ) / n * (rGrid (Fin.last d) (p.1 (Fin.last d)) ^ 2 /
        (4 * gridGamma δg p.2.2)) * ((∑ j : Fin (dims (Fin.last (d + 2))), (G.1 (Fin.last (d + 1))
        j ^ 2 + fq2Bar (G.1 (Fin.last (d + 1)) j) (4 * gridGamma δg p.2.2 * νMap p /
          rGrid (Fin.last d) (p.1 (Fin.last d)) ^ 2))) / (dims (Fin.last (d + 2)) : ℝ)) -
      νMap p * (2 * (mode.threshold 1 : ℝ) - (dims (Fin.last (d + 2)) : ℝ) / n)) :
    φ / 2 ≤ fRdMultiBall mode R dims G := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_eq : √(dims 0 : ℝ) = √(n : ℝ) := by rw [hm0]
  have hm_pos_r : ∀ j, 0 < (dims j : ℝ) := fun j ↦ Nat.cast_pos.mpr (NeZero.pos (dims j))
  rw [fRdMultiBall_eq_sInf_norm]
  let S : Set ℝ := {v : ℝ | ∃ z : (j : Fin (d + 2)) → Fin (dims j.succ) → ℝ,
    (∀ j : Fin (d + 2), euclNorm (z j) ≤ R j * √(dims 0 : ℝ) ^ (j.val + 1)) ∧
    fInj mode (dims 0) (z (Fin.last (d + 1))) < 0 ∧ v = euclNorm (fun i ↦ G.1 0 i - z 0 i) -
      euclNorm (G.2 0) + (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
        euclNorm (fun i ↦ euclNorm (reluVec (z j.castSucc)) * G.1 j.succ i - z j.succ i)) +
      (∑ j : Fin (d + 1), ((√(dims 0 : ℝ))⁻¹) ^ (j.val + 1) *
        (∑ a : Fin (dims j.castSucc.succ), relu (z j.castSucc a) * G.2 j.succ a))}
  have hsInf_ge : (φ / 2) * √(n : ℝ) ≤ sInf S := by
    refine le_csInf ⟨_, 0, fun j ↦ ?_, fInj_zero_lt_zero mode (dims 0) (dims (Fin.last (d + 2))),
      rfl⟩ ?_
    · simp only [Pi.zero_apply, euclNorm_zero]
      exact mul_nonneg (hR_pos j).le (pow_nonneg (Real.sqrt_nonneg _) _)
    rintro v ⟨z, hz, hfi, rfl⟩
    have hpert_ex : ∀ i : Fin (d + 1), ∃ (k : Fin ⌊R i.castSucc / δ i⌋₊)
        (z'i : Fin (dims i.castSucc.succ) → ℝ),
        euclNorm (reluVec z'i) = rGrid i k * √(n : ℝ) ^ (i.val + 1) ∧
        euclNorm (z'i - z i.castSucc) ≤ 4 * δ i * √(n : ℝ) ^ (i.val + 1) ∧
        euclNorm (reluVec z'i - reluVec (z i.castSucc)) ≤ 2 * δ i * √(n : ℝ) ^ (i.val + 1) := by
      intro i; obtain ⟨k, z'i, _, _, _, hrv, hdiff, hrvd⟩ := exists_grid_relu_norm_perturbation
        (R := R i.castSucc) (δ := δ i) (s := √(n : ℝ) ^ (i.val + 1)) (pow_pos hsn _) (hδ i)
        (h2δ i) (hmbig i) (z i.castSucc) (by simpa only [hm0, Fin.val_castSucc] using hz i.castSucc)
      rw [← hrGrid i k] at hrv; exact ⟨k, z'i, hrv, hdiff, hrvd⟩
    choose kHid z' hz'_rv hz'_diff hrv_diff using hpert_ex
    let rHid : Fin (d + 1) → ℝ := fun j ↦ rGrid j (kHid j)
    have hprev_ge (i : Fin (d + 1)) : rMin ≤ prevRadius rHid i :=
      (hrMin_le i).trans (prevRadius_le_prevRadius (fun j ↦ hr_ge j (kHid j)) i)
    let uHid : Fin (d + 1) → ℝ := fun i ↦ ((√(n : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦
      (prevRadius rHid i * √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a)) /
      (prevRadius rHid i * √(n : ℝ))
    let uLast : ℝ := ((√(n : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦ (rHid (Fin.last d) *
      √(n : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - z (Fin.last (d + 1)) j)) / √(n : ℝ)
    have hslice_ge : (5 * φ / 8) * √(n : ℝ) ≤ (∑ i : Fin (d + 1), (√(n : ℝ))⁻¹ ^ i.val *
        euclNorm (fun a ↦ (prevRadius rHid i * √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a)) +
        (√(n : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦ (rHid (Fin.last d) * √(n : ℝ) ^ (d + 1)) *
          G.1 (Fin.last (d + 1)) j - z (Fin.last (d + 1)) j) - euclNorm (G.2 0) +
        ∑ i : Fin (d + 1), (√(n : ℝ))⁻¹ ^ (i.val + 1) * ∑ a, relu (z' i a) * G.2 i.succ a := by
      by_cases hu_box : (∀ i : Fin (d + 1), uHid i ≤ M) ∧ uLast ≤ M
      · choose gHidIdx hkHid using fun i : Fin (d + 1) ↦ exists_gridGamma_secant_le hδg
          (div_nonneg (mul_nonneg (by positivity) (euclNorm_nonneg _))
            (mul_pos (lt_of_lt_of_le hrMin (hprev_ge i)) hsn).le) ((hu_box.1 i).trans hM_le)
        obtain ⟨gLastIdx, hkLast⟩ := exists_gridGamma_secant_le hδg (div_nonneg (mul_nonneg
          (by positivity) (euclNorm_nonneg _)) hsn.le) (hu_box.2.trans hM_le)
        let p := (kHid, gHidIdx, gLastIdx)
        let gHid : Fin (d + 1) → ℝ := fun i ↦ gridGamma δg (gHidIdx i)
        let gLast : ℝ := gridGamma δg gLastIdx
        have hδg' : (1 + ∑ i : Fin (d + 1), prevRadius rHid i) * (δg / 4) * √(n : ℝ) ≤
            (φ / 32) * √(n : ℝ) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ prevRadius_le_prevRadius
            (fun j ↦ hr_le j (kHid j)) i)) (by positivity)).trans hδg_bnd) hsn.le
        have hhid_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ rdtMulti_hidden_cell n
          hn_pos hm_pos_r G z' (rHid := rHid) (gHid := gHid) (γHid := γMap p) (αHid := αHid) i
          (fun j ↦ lt_of_lt_of_le (hδ j) (hr_ge j (kHid j))) (gridGamma_pos hδg (gHidIdx i))
          (hden_pos p i) (hz'_rv i) (hkHid i) (h_fq1 p i)
        have hlast := rdtMulti_last_cell mode n hn_pos hm0 (hm_pos_r (Fin.last (d + 2))) G
          (z (Fin.last (d + 1))) (lt_of_lt_of_le (hδ (Fin.last d)) (hr_ge (Fin.last d)
          (kHid (Fin.last d)))) (gridGamma_pos hδg gLastIdx) (hν_nn p) hfi hkLast (h_fq2 p)
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hhid_sum
        have htol_sum : ∑ _i : Fin (d + 1), (φ / (32 * (d + 2 : ℝ))) * √(n : ℝ) +
            (φ / (32 * (d + 2 : ℝ))) * √(n : ℝ) = (φ / 32) * √(n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast
          field_simp [(by positivity : (d : ℝ) + 2 ≠ 0)]; ring
        have hsum_hid_eq : (∑ i : Fin (d + 1), prevRadius rHid i * (gHid i + αHid i * fq1 (gHid i)
            (γMap p i) - γMap p i * rHid i ^ 2 / prevRadius rHid i ^ 2)) * √(n : ℝ) = (∑ i,
            prevRadius rHid i * (gHid i + αHid i * fq1 (gHid i) (γMap p i) - γMap p i * rHid i ^ 2 /
              prevRadius rHid i ^ 2 - δg / 4) * √(n : ℝ)) +
            (∑ i : Fin (d + 1), prevRadius rHid i) * (δg / 4) * √(n : ℝ) := by
          simp_rw [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hker_eq : rdtKernelMulti mode αHid αLast rHid gHid gLast (νMap p) (γMap p) * √(n : ℝ) =
            ((∑ i, prevRadius rHid i * (gHid i + αHid i * fq1 (gHid i) (γMap p i) - γMap p i *
              rHid i ^ 2 / prevRadius rHid i ^ 2 - δg / 4) * √(n : ℝ)) + (gLast + αLast *
              (rHid (Fin.last d) ^ 2 * fq2 (4 * gLast * νMap p / rHid (Fin.last d) ^ 2)) /
              (4 * gLast) - νMap p * (2 * (mode.threshold 1 : ℝ) - αLast) - δg / 4) * √(n : ℝ) -
              (1 + φ / 32) * √(n : ℝ)) + (1 + ∑ i, prevRadius rHid i) * (δg / 4) * √(n : ℝ) +
            (φ / 32) * √(n : ℝ) := by
          rw [rdtKernelMulti_def]; simp only [sub_mul, add_mul]; rw [hsum_hid_eq]; ring
        have hkern_s := mul_le_mul_of_nonneg_right (hkern_ge p) hsn.le
        dsimp only [p, gHid, gLast] at hker_eq hkern_s
        linarith only [hkern_s, hker_eq, hδg', htol_sum, hhid_sum, hlast, h_h0_norm,
          mul_le_mul_of_nonneg_right (by linarith only [hφ] : 5 * φ / 8 ≤ 3 * φ / 4) hsn.le]
      · let M₀ : ℝ := 1 + φ / 32 + (∑ i : Fin (d + 1), R i.castSucc * Bh i) + 5 * φ / 8
        have hnorm_gt : M₀ * √(n : ℝ) < (∑ i : Fin (d + 1), (√(n : ℝ))⁻¹ ^ i.val * euclNorm
            (fun a ↦ (prevRadius rHid i * √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a)) +
            (√(n : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦ (rHid (Fin.last d) * √(n : ℝ) ^ (d + 1)) *
              G.1 (Fin.last (d + 1)) j - z (Fin.last (d + 1)) j) := by
          have hhid_nn (i : Fin (d + 1)) : 0 ≤ (√(n : ℝ))⁻¹ ^ i.val * euclNorm (fun a ↦
              (prevRadius rHid i * √(n : ℝ) ^ i.val) * G.1 i.castSucc a - z' i a) :=
            mul_nonneg (by positivity) (euclNorm_nonneg _)
          have hlast_nn : 0 ≤ (√(n : ℝ))⁻¹ ^ (d + 1) * euclNorm (fun j ↦ (rHid (Fin.last d) *
              √(n : ℝ) ^ (d + 1)) * G.1 (Fin.last (d + 1)) j - z (Fin.last (d + 1)) j) :=
            mul_nonneg (by positivity) (euclNorm_nonneg _)
          by_cases hu1 : ∀ i : Fin (d + 1), uHid i ≤ M
          · have hlt := (lt_div_iff₀ hsn).mp (not_le.mp fun h2 ↦ hu_box ⟨hu1, h2⟩)
            have hM_ge' : M₀ ≤ M := hM_ge
            linarith only [hlt, mul_le_mul_of_nonneg_right hM_ge' hsn.le,
              Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ hhid_nn i]
          · push Not at hu1; obtain ⟨i₀, hi₀⟩ := hu1
            have hlt := (lt_div_iff₀ (mul_pos (lt_of_lt_of_le hrMin (hprev_ge i₀)) hsn)).mp hi₀
            have hM_le' : M₀ ≤ M * prevRadius rHid i₀ := ((div_le_iff₀ (lt_min one_pos
              hrMin)).mp hM_div).trans (mul_le_mul_of_nonneg_left ((min_le_right 1 rMin).trans
              (hprev_ge i₀)) hM.le)
            have hM_s := mul_le_mul_of_nonneg_right hM_le' hsn.le; rw [mul_assoc] at hM_s
            linarith only [hlt, hM_s, Finset.single_le_sum (fun i _ ↦ hhid_nn i)
              (Finset.mem_univ i₀), hlast_nn]
        have hcs_i (i : Fin (d + 1)) : -(R i.castSucc * Bh i * √(n : ℝ)) ≤ (√(n : ℝ))⁻¹ ^
            (i.val + 1) * ∑ a : Fin (dims i.castSucc.succ), relu (z' i a) * G.2 i.succ a := by
          have heq : (∑ a : Fin (dims i.castSucc.succ), relu (z' i a) * G.2 i.succ a) =
              ∑ a, reluVec (z' i) a * G.2 i.succ a :=
            Finset.sum_congr rfl fun a _ ↦ by rw [TauCeti.Probability.reluVec_apply]
          have hcs := heq ▸ neg_le_of_abs_le (abs_sum_mul_le_euclNorm (reluVec (z' i)) (G.2 i.succ))
          rw [hz'_rv i] at hcs
          have hm := mul_le_mul_of_nonneg_left ((neg_le_neg (mul_le_mul_of_nonneg_left (h_h_norm i)
            (mul_nonneg (lt_of_lt_of_le (hδ i) (hr_ge i (kHid i))).le (pow_nonneg hsn.le _)))).trans
            hcs) (pow_nonneg (inv_nonneg.mpr hsn.le) (i.val + 1))
          have hcan : (√(n : ℝ))⁻¹ ^ (i.val + 1) * -(rHid i * √(n : ℝ) ^ (i.val + 1) *
              (Bh i * √(n : ℝ))) = -(rHid i * Bh i * √(n : ℝ)) := by
            rw [inv_pow]; field_simp [hsn.ne']
          linarith only [hm, hcan, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hr_le i (kHid i)) (hBh i).le) hsn.le]
        have hcs_sum : -(∑ i : Fin (d + 1), R i.castSucc * Bh i) * √(n : ℝ) ≤ ∑ i : Fin (d + 1),
            (√(n : ℝ))⁻¹ ^ (i.val + 1) * ∑ a, relu (z' i a) * G.2 i.succ a := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i _ ↦ hcs_i i
        have hM₀_s : M₀ * √(n : ℝ) - (1 + φ / 32) * √(n : ℝ) - (∑ i : Fin (d + 1),
            R i.castSucc * Bh i) * √(n : ℝ) = (5 * φ / 8) * √(n : ℝ) := by dsimp [M₀]; ring
        linarith only [hnorm_gt, h_h0_norm, hcs_sum, hM₀_s]
    have hpert := rdtMulti_perturbation_gap G z z' rHid δ Bh Bg hsn hz'_rv hz'_diff hrv_diff
      h_h_norm h_g_norm
    have hgap : (φ / 2) * √(n : ℝ) + (φ / 16) * √(n : ℝ) < (5 * φ / 8) * √(n : ℝ) := by
      rw [← add_mul]; exact mul_lt_mul_of_pos_right (by linarith only [hφ]) hsn
    rw [hsqrt_eq]; linarith only [hslice_ge, hpert, mul_le_mul_of_nonneg_right hδ_err hsn.le, hgap]
  calc φ / 2 = (√(dims 0 : ℝ))⁻¹ * ((φ / 2) * √(n : ℝ)) := by rw [hsqrt_eq]; field_simp [hsn.ne']
    _ ≤ (√(dims 0 : ℝ))⁻¹ * sInf S := mul_le_mul_of_nonneg_left hsInf_ge (by positivity)

/-! ### Part 3: Unconditional Multi-Layer Concentration and Injectivity Bridge -/

private lemma measurableSet_abs_avg_lt (Ω : Type*) [MeasurableSpace Ω] (k : ℕ)
    (f : Ω → Fin k → ℝ) (hf : ∀ a, Measurable (fun ω ↦ f ω a)) (c m_r tol : ℝ) :
    MeasurableSet {ω | |(∑ a : Fin k, f ω a) / m_r - c| < tol} :=
  measurableSet_lt (continuous_abs.measurable.comp (((Finset.measurable_sum Finset.univ
    fun a _ ↦ hf a).div_const m_r).sub_const c)) measurable_const

private lemma eventually_abs_sub_mul_le {f : ℕ → ℝ} {a c ε : ℝ} (hf : Tendsto f atTop (nhds a))
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, |(f n - a) * c| ≤ ε :=
  ((by simpa only [sub_self, zero_mul, abs_zero] using ((hf.sub_const a).mul_const c).abs :
    Tendsto (fun n ↦ |(f n - a) * c|) atTop (nhds 0)).eventually (gt_mem_nhds hε)).mono
    fun _ h ↦ h.le

private lemma eventually_le_add_one {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (nhds a)) :
    ∀ᶠ n : ℕ in atTop, f n ≤ a + 1 :=
  (hf.eventually (gt_mem_nhds (lt_add_one a))).mono fun _ h ↦ h.le

private lemma avg_linear_lower {r c A μ α T ν tol eps B : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hrc : r * c ≤ B) (havg : |A - μ| < tol) (htol : tol = eps / (2 * (B + 1)))
    (hdiff : |(r - α) * (c * μ + ν)| ≤ eps / 2) :
    α * c * μ - ν * (T - α) - eps ≤ r * c * A - ν * (T - r) := by
  have hB : 0 < B + 1 := by linarith [mul_nonneg hr hc]
  have h1 : |r * c * (A - μ)| ≤ eps / 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hr hc)]
    exact (mul_le_mul (by linarith) havg.le (abs_nonneg _) hB.le).trans_eq
      (by rw [htol, ← div_div eps 2 _]; exact mul_div_cancel₀ _ hB.ne')
  linarith only [(abs_le.mp h1).1, (abs_le.mp hdiff).1, show r * c * A - ν * (T - r) -
    (α * c * μ - ν * (T - α)) = r * c * (A - μ) + (r - α) * (c * μ + ν) by ring]

private lemma exists_dual_on_multi_grid (mode : InjectivityMode) {d : ℕ} {αHid : Fin (d + 1) → ℝ}
    {αLast φ δg : ℝ} (hpos : 0 < φ) (hφ : φ = rdtObjectiveMulti mode αHid αLast) (hδg : 0 < δg)
    {K : Fin (d + 1) → ℕ} {N : ℕ} {rGrid : (i : Fin (d + 1)) → Fin (K i) → ℝ}
    (hr_pos : ∀ i k, 0 < rGrid i k) :
    ∃ (νMap : (((i : Fin (d + 1)) → Fin (K i)) × ((i : Fin (d + 1)) → Fin N) × Fin N) → ℝ)
      (γMap : (((i : Fin (d + 1)) → Fin (K i)) × ((i : Fin (d + 1)) → Fin N) × Fin N) →
        Fin (d + 1) → ℝ), (∀ p, 0 ≤ νMap p) ∧
      (∀ p i, 0 < 1 + 4 * γMap p i * gridGamma δg (p.2.1 i)) ∧
      (∀ p, 7 * φ / 8 ≤ rdtKernelMulti mode αHid αLast (fun i ↦ rGrid i (p.1 i))
        (fun i ↦ gridGamma δg (p.2.1 i)) (gridGamma δg p.2.2) (νMap p) (γMap p)) := by
  have hS_bdd : BddBelow {val : ℝ | ∃ (rHid gbarHid : Fin (d + 1) → ℝ) (gbarLast : ℝ),
      (∀ i, 0 < rHid i) ∧ (∀ i, 0 < gbarHid i) ∧ 0 < gbarLast ∧
      val = sSup {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ), 0 ≤ ν ∧
        (∀ i, 0 < 1 + 4 * γHid i * gbarHid i) ∧
        w = rdtKernelMulti mode αHid αLast rHid gbarHid gbarLast ν γHid}} := by
    by_contra hnb
    have h0 : φ = 0 := by rw [hφ, rdtObjectiveMulti_def]; exact Real.sInf_of_not_bddBelow hnb
    linarith
  have hchoice : ∀ p : ((i : Fin (d + 1)) → Fin (K i)) × ((i : Fin (d + 1)) → Fin N) × Fin N,
      ∃ q : ℝ × (Fin (d + 1) → ℝ), 0 ≤ q.1 ∧ (∀ i, 0 < 1 + 4 * q.2 i * gridGamma δg (p.2.1 i)) ∧
        7 * φ / 8 ≤ rdtKernelMulti mode αHid αLast (fun i ↦ rGrid i (p.1 i))
          (fun i ↦ gridGamma δg (p.2.1 i)) (gridGamma δg p.2.2) q.1 q.2 := by
    intro p; let W : Set ℝ := {w : ℝ | ∃ (ν : ℝ) (γHid : Fin (d + 1) → ℝ), 0 ≤ ν ∧
      (∀ i, 0 < 1 + 4 * γHid i * gridGamma δg (p.2.1 i)) ∧ w = rdtKernelMulti mode αHid αLast
        (fun i ↦ rGrid i (p.1 i)) (fun i ↦ gridGamma δg (p.2.1 i)) (gridGamma δg p.2.2) ν γHid}
    by_cases hW_bdd : BddAbove W
    · have hinf_le : φ ≤ sSup W := by
        rw [hφ, rdtObjectiveMulti_def]; exact csInf_le hS_bdd ⟨_, _, _, fun i ↦ hr_pos i (p.1 i),
          fun i ↦ gridGamma_pos hδg (p.2.1 i), gridGamma_pos hδg p.2.2, rfl⟩
      obtain ⟨w, ⟨ν, γHid, hν, hden, rfl⟩, hw⟩ := exists_lt_of_lt_csSup
        (⟨_, 0, 0, le_rfl, fun _ ↦ by norm_num, rfl⟩ : W.Nonempty)
        (by linarith : 7 * φ / 8 < sSup W)
      exact ⟨(ν, γHid), hν, hden, hw.le⟩
    · rw [not_bddAbove_iff] at hW_bdd
      obtain ⟨w, ⟨ν, γHid, hν, hden, rfl⟩, hw⟩ := hW_bdd (7 * φ / 8)
      exact ⟨(ν, γHid), hν, hden, hw.le⟩
  choose dualPair hν hden hkern using hchoice
  exact ⟨fun p ↦ (dualPair p).1, fun p ↦ (dualPair p).2, hν, hden, hkern⟩

private lemma tendsto_measureReal_dual_sq {d : ℕ} (m : ℕ → Fin (d + 3) → ℕ) (k : ℕ → ℕ)
    (proj : ∀ n, GaussianDualMulti (m n) → Fin (k n) → ℝ)
    (hmp : ∀ n, MeasurePreserving (proj n) (gaussianDualMultiMeasure (m n))
      (Measure.pi fun _ : Fin (k n) ↦ gaussianReal 0 1))
    (hk : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop) {tol : ℝ} (htol : 0 < tol)
    (E : ∀ n, Set (GaussianDualMulti (m n)))
    (hE : ∀ n, E n = (proj n) ⁻¹' {x | |(∑ a, x a ^ 2) / (k n : ℝ) - 1| < tol}) :
    (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E n)) atTop (nhds 1) := by
  have hm (n : ℕ) : MeasurableSet {x : Fin (k n) → ℝ | |(∑ a, x a ^ 2) / (k n : ℝ) - 1| < tol} :=
    measurableSet_abs_avg_lt (Fin (k n) → ℝ) (k n) (fun x a ↦ x a ^ 2)
      (fun a ↦ (measurable_pi_apply a).pow_const 2) 1 (k n : ℝ) tol
  refine ⟨fun n ↦ (hE n) ▸ (hm n).preimage (hmp n).measurable,
    (tendsto_measureReal_pi_sq_div_sub_one_lt hk htol).congr fun n ↦ ?_⟩
  rw [hE n]; exact ((hmp n).measureReal_preimage (hm n).nullMeasurableSet).symm

private lemma tendsto_measureReal_dual_fq1 {d : ℕ} (m : ℕ → Fin (d + 3) → ℕ) (i : Fin (d + 1))
    (hm : Tendsto (fun n ↦ (m n i.castSucc.succ : ℝ)) atTop atTop) {gbar γ tol : ℝ}
    (hg : 0 < gbar) (hden : 0 < 1 + 4 * γ * gbar) (htol : 0 < tol)
    (E : ∀ n, Set (GaussianDualMulti (m n)))
    (hE : ∀ n, E n = (fun G : GaussianDualMulti (m n) ↦ (G.1 i.castSucc, G.2 i.succ)) ⁻¹'
      {v : (Fin (m n i.castSucc.succ) → ℝ) × (Fin (m n i.castSucc.succ) → ℝ) |
        |(∑ a, fq1Bar (v.1 a) (v.2 a) gbar γ) / (m n i.castSucc.succ : ℝ) - fq1 gbar γ| < tol}) :
    (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E n)) atTop (nhds 1) := by
  have hS (n : ℕ) : MeasurableSet
      {v : (Fin (m n i.castSucc.succ) → ℝ) × (Fin (m n i.castSucc.succ) → ℝ) |
        |(∑ a, fq1Bar (v.1 a) (v.2 a) gbar γ) / (m n i.castSucc.succ : ℝ) - fq1 gbar γ| < tol} :=
    measurableSet_abs_avg_lt ((Fin (m n i.castSucc.succ) → ℝ) ×
      (Fin (m n i.castSucc.succ) → ℝ)) (m n i.castSucc.succ) (fun v a ↦ fq1Bar (v.1 a) (v.2 a)
      gbar γ) (fun a ↦ (continuous_fq1Bar hg hden).measurable.comp (by fun_prop : Measurable fun v :
      (Fin (m n i.castSucc.succ) → ℝ) × (Fin (m n i.castSucc.succ) → ℝ) ↦ (v.1 a, v.2 a)))
      (fq1 gbar γ) (m n i.castSucc.succ : ℝ) tol
  refine ⟨fun n ↦ (hE n) ▸ (hS n).preimage (mp_dualMulti_gh (m n) i).measurable,
    (tendsto_measureReal_prod_fq1_lt hm hg hden htol).congr fun n ↦ ?_⟩
  rw [hE n]; exact ((mp_dualMulti_gh (m n) i).measureReal_preimage (hS n).nullMeasurableSet).symm

private lemma tendsto_measureReal_dual_fq2 {d : ℕ} (m : ℕ → Fin (d + 3) → ℕ)
    (hm : Tendsto (fun n ↦ (m n (Fin.last (d + 2)) : ℝ)) atTop atTop) {ν₁ tol : ℝ}
    (hν₁ : 0 ≤ ν₁) (htol : 0 < tol) (E : ∀ n, Set (GaussianDualMulti (m n)))
    (hE : ∀ n, E n = (fun G : GaussianDualMulti (m n) ↦ G.1 (Fin.last (d + 1))) ⁻¹'
      {g : Fin (m n (Fin.last (d + 2))) → ℝ |
        |(∑ j, (g j ^ 2 + fq2Bar (g j) ν₁)) / (m n (Fin.last (d + 2)) : ℝ) - fq2 ν₁| < tol}) :
    (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E n)) atTop (nhds 1) := by
  have hS (n : ℕ) : MeasurableSet {g : Fin (m n (Fin.last (d + 2))) → ℝ |
      |(∑ j, (g j ^ 2 + fq2Bar (g j) ν₁)) / (m n (Fin.last (d + 2)) : ℝ) - fq2 ν₁| < tol} :=
    measurableSet_abs_avg_lt (Fin (m n (Fin.last (d + 2))) → ℝ) (m n (Fin.last (d + 2)))
      (fun g j ↦ g j ^ 2 + fq2Bar (g j) ν₁) (fun j ↦ ((continuous_id.pow 2).add
      (continuous_fq2Bar hν₁)).measurable.comp (measurable_pi_apply j))
      (fq2 ν₁) (m n (Fin.last (d + 2)) : ℝ) tol
  refine ⟨fun n ↦ (hE n) ▸ (hS n).preimage (mp_dualMulti_g (m n) (Fin.last (d + 1))).measurable,
    (tendsto_measureReal_pi_fq2_lt hm hν₁ htol).congr fun n ↦ ?_⟩
  rw [hE n]
  exact ((mp_dualMulti_g (m n) (Fin.last (d + 1))).measureReal_preimage
    (hS n).nullMeasurableSet).symm

private lemma tendsto_measureReal_dualGoodSet {d : ℕ} {m : ℕ → Fin (d + 3) → ℕ} {P : Type*}
    [Finite P] (E_h0 : ∀ n, Set (GaussianDualMulti (m n)))
    (E_h E_g : Fin (d + 1) → ∀ n, Set (GaussianDualMulti (m n)))
    (E_fq1 : P × Fin (d + 1) → ∀ n, Set (GaussianDualMulti (m n)))
    (E_fq2 : P → ∀ n, Set (GaussianDualMulti (m n)))
    (hEh0 : (∀ n, MeasurableSet (E_h0 n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_h0 n)) atTop (nhds 1))
    (hEh : ∀ i, (∀ n, MeasurableSet (E_h i n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_h i n)) atTop (nhds 1))
    (hEg : ∀ i, (∀ n, MeasurableSet (E_g i n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_g i n)) atTop (nhds 1))
    (hEfq1 : ∀ q, (∀ n, MeasurableSet (E_fq1 q n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_fq1 q n)) atTop (nhds 1))
    (hEfq2 : ∀ p, (∀ n, MeasurableSet (E_fq2 p n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_fq2 p n)) atTop (nhds 1)) :
    Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real
      (E_h0 n ∩ (⋂ i, E_h i n) ∩ (⋂ i, E_g i n) ∩ (⋂ q, E_fq1 q n) ∩ (⋂ p, E_fq2 p n)))
      atTop (nhds 1) := by
  let μ := fun n ↦ gaussianDualMultiMeasure (m n)
  have h1m (n : ℕ) := MeasurableSet.iInter fun i ↦ (hEh i).1 n
  have h2m (n : ℕ) := MeasurableSet.iInter fun i ↦ (hEg i).1 n
  have h3m (n : ℕ) := MeasurableSet.iInter fun q ↦ (hEfq1 q).1 n
  have h01 := tendsto_measureReal_inter_one μ E_h0 (fun n ↦ ⋂ i, E_h i n) hEh0.1 h1m hEh0.2
    (tendsto_measureReal_iInter_one μ E_h (fun i ↦ (hEh i).1) (fun i ↦ (hEh i).2))
  have h012 := tendsto_measureReal_inter_one μ (fun n ↦ E_h0 n ∩ ⋂ i, E_h i n)
    (fun n ↦ ⋂ i, E_g i n) (fun n ↦ (hEh0.1 n).inter (h1m n)) h2m h01
    (tendsto_measureReal_iInter_one μ E_g (fun i ↦ (hEg i).1) (fun i ↦ (hEg i).2))
  have h0123 := tendsto_measureReal_inter_one μ (fun n ↦ E_h0 n ∩ (⋂ i, E_h i n) ∩ ⋂ i, E_g i n)
    (fun n ↦ ⋂ q, E_fq1 q n) (fun n ↦ ((hEh0.1 n).inter (h1m n)).inter (h2m n)) h3m h012
    (tendsto_measureReal_iInter_one μ E_fq1 (fun q ↦ (hEfq1 q).1) (fun q ↦ (hEfq1 q).2))
  exact tendsto_measureReal_inter_one μ (fun n ↦ E_h0 n ∩ (⋂ i, E_h i n) ∩ (⋂ i, E_g i n) ∩
    ⋂ q, E_fq1 q n) (fun n ↦ ⋂ p, E_fq2 p n) (fun n ↦ (((hEh0.1 n).inter (h1m n)).inter
    (h2m n)).inter (h3m n)) (fun n ↦ MeasurableSet.iInter fun p ↦ (hEfq2 p).1 n) h0123
    (tendsto_measureReal_iInter_one μ E_fq2 (fun p ↦ (hEfq2 p).1) (fun p ↦ (hEfq2 p).2))

private lemma tendsto_measureReal_fRdMultiBall_ge_half_of_rdtObjectiveMulti_pos
    (mode : InjectivityMode) {d : ℕ} {αHid : Fin (d + 1) → ℝ} {αLast : ℝ}
    (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast) {m : ℕ → Fin (d + 3) → ℕ}
    (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hpos : 0 < rdtObjectiveMulti mode αHid αLast) :
    let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
    let R := defaultBallRadii α; let φ := rdtObjectiveMulti mode αHid αLast
    Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real
      {G | φ / 2 ≤ fRdMultiBall mode R (m n) G}) atTop (nhds 1) := by
  classical
  intro α R φ
  have hφ : 0 < φ := hpos
  have hα : ∀ j : Fin (d + 3), 0 < α j := fun j ↦ Fin.lastCases (by simpa [α] using hαLast)
    (fun k ↦ by simpa [α] using Fin.cases zero_lt_one hαHid k) j
  have hR_pos : ∀ j : Fin (d + 2), 0 < R j := defaultBallRadii_pos α
  obtain ⟨hm0, _, hlim⟩ := (isProportionalRegime_iff m α).mp hprop
  have hm_div_hid (i : Fin (d + 1)) : Tendsto (fun n ↦ (m n i.castSucc.succ : ℝ) / n) atTop
      (nhds (αHid i)) := by
    have hα_eq : α i.castSucc.succ = αHid i := by
      dsimp [α]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]; rfl
    simpa only [hα_eq] using hlim i.castSucc.succ
  have hm_div_last : Tendsto (fun n ↦ (m n (Fin.last (d + 2)) : ℝ) / n) atTop (nhds αLast) := by
    simpa only [show α (Fin.last (d + 2)) = αLast from Fin.snoc_last _ _] using
      hlim (Fin.last (d + 2))
  have hm0_lim : Tendsto (fun n : ℕ ↦ (m n 0 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.congr fun n ↦ (hm0 n).symm ▸ rfl
  have hm_hid_lim (i : Fin (d + 1)) := tendsto_atTop_of_div_tendsto_pos (hαHid i) (hm_div_hid i)
  have hm_succ_lim (i : Fin (d + 1)) :=
    tendsto_atTop_of_div_tendsto_pos (hα i.succ.succ) (hlim i.succ.succ)
  have hm_last_lim := tendsto_atTop_of_div_tendsto_pos hαLast hm_div_last
  let Bh : Fin (d + 1) → ℝ := fun i ↦ √(2 * (αHid i + 1))
  let Bg : Fin (d + 1) → ℝ := fun i ↦ √(2 * (α i.succ.succ + 1))
  have hBh : ∀ i, 0 < Bh i := fun i ↦ Real.sqrt_pos.mpr (by have := hαHid i; positivity)
  have hBg : ∀ i, 0 < Bg i := fun i ↦ Real.sqrt_pos.mpr (by have := hα i.succ.succ; positivity)
  let Cpert : Fin (d + 1) → ℝ := fun i ↦ 4 + 2 * Bh i + 2 * Bg i
  have hCpert : ∀ i, 0 < Cpert i := fun i ↦ by dsimp [Cpert]; linarith [hBh i, hBg i]
  let δ : Fin (d + 1) → ℝ := fun i ↦ min (R i.castSucc / 4) (φ / (16 * ((d + 1 : ℝ) * Cpert i)))
  have hδ : ∀ i, 0 < δ i := fun i ↦
    lt_min (by have := hR_pos i.castSucc; positivity) (by have := hCpert i; positivity)
  have h2δ : ∀ i, 2 * δ i < R i.castSucc := fun i ↦ by
    have := min_le_left (R i.castSucc / 4) (φ / (16 * ((d + 1 : ℝ) * Cpert i)))
    linarith [hR_pos i.castSucc]
  have hδ_err : (∑ i : Fin (d + 1), Cpert i * δ i) ≤ φ / 16 := by
    refine (Finset.sum_le_sum (g := fun _ : Fin (d + 1) ↦ φ / (16 * (d + 1 : ℝ))) fun i _ ↦ ?_)
      |>.trans_eq ?_
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (hCpert i).le).trans_eq
        (show Cpert i * (φ / (16 * ((d + 1 : ℝ) * Cpert i))) = φ / (16 * (d + 1 : ℝ)) by
          field_simp [(hCpert i).ne', (by positivity : (d : ℝ) + 1 ≠ 0)])
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [(by positivity : (d : ℝ) + 1 ≠ 0)]
  let K : Fin (d + 1) → ℕ := fun i ↦ ⌊R i.castSucc / δ i⌋₊
  let rGrid : (i : Fin (d + 1)) → Fin (K i) → ℝ := fun i k ↦ ((k.val : ℝ) + 1) * δ i
  have hr_ge : ∀ i k, δ i ≤ rGrid i k := fun i k ↦ by
    dsimp [rGrid]; nlinarith [Nat.cast_nonneg (α := ℝ) k.val, hδ i]
  have hr_pos : ∀ i k, 0 < rGrid i k := fun i k ↦ lt_of_lt_of_le (hδ i) (hr_ge i k)
  have hr_le : ∀ i k, rGrid i k ≤ R i.castSucc := fun i k ↦ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast k.isLt : (k.val : ℝ) + 1 ≤ K i) (hδ i).le).trans ((mul_le_mul_of_nonneg_right
      (Nat.floor_le (div_nonneg (hR_pos i.castSucc).le (hδ i).le)) (hδ i).le).trans_eq
      (div_mul_cancel₀ _ (hδ i).ne'))
  let pBound : Fin (d + 1) → ℝ := prevRadius (fun j ↦ R j.castSucc)
  have hpBound_pos : ∀ i, 0 < pBound i := prevRadius_pos_of_pos fun j ↦ hR_pos j.castSucc
  let Cprev : ℝ := 1 + ∑ i : Fin (d + 1), pBound i
  have hCprev_pos : 0 < Cprev := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hpBound_pos i).le
    dsimp [Cprev]; linarith
  let δg : ℝ := φ / (8 * Cprev)
  have hδg : 0 < δg := by positivity
  have hδg_bnd : (1 + ∑ i : Fin (d + 1), pBound i) * (δg / 4) ≤ φ / 32 := le_of_eq (by
    change Cprev * (φ / (8 * Cprev) / 4) = φ / 32
    field_simp [hCprev_pos.ne']; ring)
  let rMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (prevRadius δ)
  have hrMin_pos : 0 < rMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ prevRadius_pos_of_pos hδ i
  let M₀ : ℝ := 1 + φ / 32 + (∑ i : Fin (d + 1), R i.castSucc * Bh i) + 5 * φ / 8
  let M : ℝ := max M₀ (M₀ / min 1 rMin)
  have hM : 0 < M := lt_of_lt_of_le (by
    have := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_nonneg (hR_pos i.castSucc).le
      (hBh i).le
    dsimp [M₀]; linarith) (le_max_left _ _)
  let N : ℕ := max 1 ⌈M / δg⌉₊
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le one_pos (le_max_left _ _))⟩
  have hM_le : M ≤ (N : ℝ) * δg := (div_le_iff₀ hδg).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈M / δg⌉₊))
  obtain ⟨νMap, γMap, hν_nn, hden_pos, hkern_ge⟩ :=
    exists_dual_on_multi_grid mode hpos rfl hδg hr_pos
  let P := ((i : Fin (d + 1)) → Fin (K i)) × ((i : Fin (d + 1)) → Fin N) × Fin N
  let epsL : ℝ := φ / (32 * (d + 2 : ℝ))
  have hepsL : 0 < epsL := by dsimp [epsL]; positivity
  let tol1 : P × Fin (d + 1) → ℝ := fun q ↦ epsL / (2 * (pBound q.2 * (αHid q.2 + 1) + 1))
  let rLast : P → ℝ := fun p ↦ rGrid (Fin.last d) (p.1 (Fin.last d))
  let ν1 : P → ℝ := fun p ↦ 4 * gridGamma δg p.2.2 * νMap p / rLast p ^ 2
  have hν1 : ∀ p, 0 ≤ ν1 p := fun p ↦ by
    have := gridGamma_pos hδg p.2.2; have := hν_nn p; dsimp [ν1]; positivity
  let tol2 : P → ℝ := fun p ↦
    epsL / (2 * ((αLast + 1) * (rLast p ^ 2 / (4 * gridGamma δg p.2.2)) + 1))
  have htol1 : ∀ q, 0 < tol1 q := fun q ↦ by
    have := hpBound_pos q.2; have := hαHid q.2; dsimp [tol1]; positivity
  have htol2 : ∀ p, 0 < tol2 p := fun p ↦ by
    have := gridGamma_pos hδg p.2.2; dsimp [tol2]; positivity
  let E_h0 : ∀ n, Set (GaussianDualMulti (m n)) := fun n ↦
    {G | |(∑ a : Fin (m n 0), G.2 0 a ^ 2) / (m n 0 : ℝ) - 1| < φ / 32}
  let E_h : Fin (d + 1) → ∀ n, Set (GaussianDualMulti (m n)) := fun i n ↦
    {G | |(∑ a : Fin (m n i.castSucc.succ), G.2 i.succ a ^ 2) / (m n i.castSucc.succ : ℝ) - 1| < 1}
  let E_g : Fin (d + 1) → ∀ n, Set (GaussianDualMulti (m n)) := fun i n ↦
    {G | |(∑ a : Fin (m n i.succ.succ), G.1 i.succ a ^ 2) / (m n i.succ.succ : ℝ) - 1| < 1}
  let E_fq1 : P × Fin (d + 1) → ∀ n, Set (GaussianDualMulti (m n)) := fun q n ↦
    {G | |(∑ a : Fin (m n q.2.castSucc.succ), fq1Bar (G.1 q.2.castSucc a) (G.2 q.2.succ a)
      (gridGamma δg (q.1.2.1 q.2)) (γMap q.1 q.2)) / (m n q.2.castSucc.succ : ℝ) -
      fq1 (gridGamma δg (q.1.2.1 q.2)) (γMap q.1 q.2)| < tol1 q}
  let E_fq2 : P → ∀ n, Set (GaussianDualMulti (m n)) := fun p n ↦
    {G | |(∑ j : Fin (m n (Fin.last (d + 2))), (G.1 (Fin.last (d + 1)) j ^ 2 +
      fq2Bar (G.1 (Fin.last (d + 1)) j) (ν1 p))) / (m n (Fin.last (d + 2)) : ℝ) -
      fq2 (ν1 p)| < tol2 p}
  have hE0 := tendsto_measureReal_dual_sq m (fun n ↦ m n 0) (fun n G ↦ G.2 0)
    (fun n ↦ mp_dualMulti_h (m n) 0) hm0_lim (by positivity : 0 < φ / 32) E_h0 (fun _ ↦ rfl)
  have hEh (i : Fin (d + 1)) : (∀ n, MeasurableSet (E_h i n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_h i n)) atTop (nhds 1) :=
    tendsto_measureReal_dual_sq m (fun n ↦ m n i.castSucc.succ) (fun n G ↦ G.2 i.succ)
      (fun n ↦ mp_dualMulti_h (m n) i.succ) (hm_hid_lim i) one_pos (E_h i) (fun _ ↦ rfl)
  have hEg (i : Fin (d + 1)) : (∀ n, MeasurableSet (E_g i n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_g i n)) atTop (nhds 1) :=
    tendsto_measureReal_dual_sq m (fun n ↦ m n i.succ.succ) (fun n G ↦ G.1 i.succ)
      (fun n ↦ mp_dualMulti_g (m n) i.succ) (hm_succ_lim i) one_pos (E_g i) (fun _ ↦ rfl)
  have hEfq1 (q : P × Fin (d + 1)) : (∀ n, MeasurableSet (E_fq1 q n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_fq1 q n)) atTop (nhds 1) :=
    tendsto_measureReal_dual_fq1 m q.2 (hm_hid_lim q.2) (gridGamma_pos hδg (q.1.2.1 q.2))
      (hden_pos q.1 q.2) (htol1 q) (E_fq1 q) (fun _ ↦ rfl)
  have hEfq2 (p : P) : (∀ n, MeasurableSet (E_fq2 p n)) ∧
      Tendsto (fun n ↦ (gaussianDualMultiMeasure (m n)).real (E_fq2 p n)) atTop (nhds 1) :=
    tendsto_measureReal_dual_fq2 m hm_last_lim (hν1 p) (htol2 p) (E_fq2 p) (fun _ ↦ rfl)
  have hE_t := tendsto_measureReal_dualGoodSet E_h0 E_h E_g E_fq1 E_fq2 hE0 hEh hEg hEfq1 hEfq2
  have hm_big : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (d + 1), (R i.castSucc / δ i) ^ 2 ≤
      (m n i.castSucc.succ : ℝ) :=
    Filter.eventually_all.mpr fun i ↦ (hm_hid_lim i).eventually_ge_atTop _
  have hm_hid_le : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (d + 1), (m n i.castSucc.succ : ℝ) / n ≤
      αHid i + 1 := Filter.eventually_all.mpr fun i ↦ eventually_le_add_one (hm_div_hid i)
  have hm_succ_le : ∀ᶠ n : ℕ in atTop, ∀ i : Fin (d + 1), (m n i.succ.succ : ℝ) / n ≤
      α i.succ.succ + 1 :=
    Filter.eventually_all.mpr fun i ↦ eventually_le_add_one (hlim i.succ.succ)
  have hdiff1_ev : ∀ᶠ n : ℕ in atTop, ∀ q : P × Fin (d + 1),
      |((m n q.2.castSucc.succ : ℝ) / n - αHid q.2) * (prevRadius (fun i ↦ rGrid i (q.1.1 i))
        q.2 * fq1 (gridGamma δg (q.1.2.1 q.2)) (γMap q.1 q.2))| ≤ epsL / 2 :=
    Filter.eventually_all.mpr fun q ↦
      eventually_abs_sub_mul_le (hm_div_hid q.2) (div_pos hepsL two_pos)
  have hdiff2_ev : ∀ᶠ n : ℕ in atTop, ∀ p : P, |((m n (Fin.last (d + 2)) : ℝ) / n - αLast) *
        ((rLast p ^ 2 / (4 * gridGamma δg p.2.2)) * fq2 (ν1 p) + νMap p)| ≤ epsL / 2 :=
    Filter.eventually_all.mpr fun p ↦ eventually_abs_sub_mul_le hm_div_last (div_pos hepsL two_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE_t tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_dimsMulti_pos hα hprop, hm_big,
    hm_hid_le, hm_succ_le, eventually_le_add_one hm_div_last, hdiff1_ev, hdiff2_ev]
    with n hn1 hdims hmbig hmh_u hms_u hml_u hdiff1 hdiff2
  have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hdims j).ne'⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hm_pos_r : ∀ j, 0 < (m n j : ℝ) := fun j ↦ Nat.cast_pos.mpr (hdims j)
  refine measureReal_mono fun G ⟨⟨⟨⟨hG_h0, hG_h⟩, hG_g⟩, hG_fq1⟩, hG_fq2⟩ ↦ ?_
  rw [Set.mem_iInter] at hG_h hG_g hG_fq1 hG_fq2
  refine fRdMultiBall_ge_half_of_goodDual mode n hn_pos (congrArg Nat.cast (hm0 n)) hR_pos hpos
    hBh hδ h2δ hmbig hδ_err rGrid (fun _ _ ↦ rfl) hr_ge hr_le hδg hrMin_pos hM
    (fun i ↦ Finset.inf'_le (prevRadius δ) (Finset.mem_univ i)) (le_max_left _ _)
    (le_max_right _ _) hM_le hδg_bnd hν_nn hden_pos hkern_ge G ?_ ?_ ?_ ?_ ?_
  · exact euclNorm_le_of_sum_sq_div_sub_one_lt (hm_pos_r 0) (by positivity) hG_h0
      (by rw [hm0 n, mul_pow, Real.sq_sqrt hn_pos.le]
          exact mul_le_mul_of_nonneg_right (by nlinarith only [hpos]) hn_pos.le)
  · exact fun i ↦ euclNorm_le_of_sum_sq_div_sub_one_lt (hm_pos_r i.castSucc.succ)
      (mul_nonneg (hBh i).le hsn.le) (hG_h i) (by
        have hm_n := (div_le_iff₀ hn_pos).mp (hmh_u i)
        rw [mul_pow, Real.sq_sqrt hn_pos.le,
          Real.sq_sqrt (by have := hαHid i; positivity)]
        linarith)
  · exact fun i ↦ euclNorm_le_of_sum_sq_div_sub_one_lt (hm_pos_r i.succ.succ)
      (mul_nonneg (hBg i).le hsn.le) (hG_g i) (by
        have hm_n := (div_le_iff₀ hn_pos).mp (hms_u i)
        rw [mul_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt (by have := hα i.succ.succ; positivity)]
        linarith)
  · intro p i
    rw [mul_comm (prevRadius (fun j ↦ rGrid j (p.1 j)) i) (αHid i),
      mul_comm (prevRadius (fun j ↦ rGrid j (p.1 j)) i) ((m n i.castSucc.succ : ℝ) / n)]
    simpa only [sub_zero, zero_mul] using avg_linear_lower
      (prevRadius_pos_of_pos (fun j ↦ hr_pos j (p.1 j)) i).le
      (by positivity : 0 ≤ (m n i.castSucc.succ : ℝ) / n)
      ((mul_le_mul (hmh_u i) (prevRadius_le_prevRadius (fun j ↦ hr_le j (p.1 j)) i)
        (prevRadius_pos_of_pos (fun j ↦ hr_pos j (p.1 j)) i).le
        (by have := hαHid i; positivity)).trans_eq (mul_comm _ _))
      (hG_fq1 (p, i)) (T := 0) (ν := 0) rfl (by simpa only [add_zero] using hdiff1 (p, i))
  · intro p
    have hcoef_nn : 0 ≤ rLast p ^ 2 / (4 * gridGamma δg p.2.2) :=
      div_nonneg (sq_nonneg _) (mul_pos zero_lt_four (gridGamma_pos hδg p.2.2)).le
    have havg := avg_linear_lower hcoef_nn (by positivity : 0 ≤ (m n (Fin.last (d + 2)) : ℝ) / n)
      (mul_le_mul_of_nonneg_right hml_u hcoef_nn) (hG_fq2 p) (T := 2 * (mode.threshold 1 : ℝ)) rfl
      (hdiff2 p)
    linarith only [havg, show αLast * (rLast p ^ 2 * fq2 (ν1 p)) / (4 * gridGamma δg p.2.2) =
      αLast * (rLast p ^ 2 / (4 * gridGamma δg p.2.2)) * fq2 (ν1 p) by ring]

public section

/-- **Unconditional multi-layer plain RDT primal probability implication
(`(eq:3layhrd18)`–`(eq:3layhrd20)`):** if `0 < rdtObjectiveMulti mode αHid αLast` (with zero
external convergence or inner-supremum boundedness assumptions), then
`ℙ(0 < fRpMulti mode (m n) W) → 1` along any proportional regime `m` with expansion ratios
`Fin.snoc (Fin.cons 1 αHid) αLast`. -/
theorem tendsto_measureReal_fRpMulti_pos_of_rdtObjectiveMulti_pos (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast : ℝ} (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hpos : 0 < rdtObjectiveMulti mode αHid αLast) :
    Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | 0 < fRpMulti mode (m n) W}) atTop (nhds 1) := by
  let α : Fin (d + 3) → ℝ := Fin.snoc (Fin.cons 1 αHid) αLast
  let R := defaultBallRadii α; let φ := rdtObjectiveMulti mode αHid αLast
  have hα : ∀ j : Fin (d + 3), 0 < α j := fun j ↦ Fin.lastCases (by simpa [α] using hαLast)
    (fun k ↦ by simpa [α] using Fin.cases zero_lt_one hαHid k) j
  have hR_nn : ∀ j, 0 ≤ R j := fun j ↦ (defaultBallRadii_pos α j).le
  have hR0 : 2 * (√(α 1) + 1) < R 0 := by
    have hα0 : α 0 = 1 := ((isProportionalRegime_iff m α).mp hprop).2.1
    dsimp only [R]; rw [defaultBallRadii_zero, hα0, Real.sqrt_one]; linarith
  have hRsucc : ∀ i : Fin (d + 1), 2 * R i.castSucc * (√(α i.succ.succ) + √(α i.succ.castSucc)) <
      R i.succ := fun i ↦ by dsimp only [R]; rw [defaultBallRadii_succ]; linarith
  let V : ℝ := 2 * (1 + ∑ i : Fin (d + 1), R i.castSucc ^ 2)
  have hV : 0 < V := by
    have := Finset.sum_nonneg (s := Finset.univ) fun (i : Fin (d + 1)) _ ↦ sq_nonneg (R i.castSucc)
    dsimp [V]; linarith
  obtain ⟨hm0, _, _⟩ := (isProportionalRegime_iff m α).mp hprop
  have hdual_ev :=
    tendsto_measureReal_fRdMultiBall_ge_half_of_rdtObjectiveMulti_pos mode hαHid hαLast hprop hpos
  let a : ℝ := (φ / 8) ^ 2 / (2 * V)
  have ha : 0 < a := by positivity
  have hconc_lim : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) * (φ / 8) ^ 2 / (2 * V))))
      atTop (nhds 0) := by
    rw [show (fun n : ℕ ↦ 2 * Real.exp (-((n : ℝ) * (φ / 8) ^ 2 / (2 * V)))) =
        fun n : ℕ ↦ 2 * Real.exp (-a * (n : ℝ)) from funext fun n ↦ by dsimp [a]; congr 2; ring]
    simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
  have hmean_ev : ∀ᶠ n : ℕ in atTop, φ / 4 + φ / 8 ≤
      ∫ G, fRdMultiBall mode R (m n) G ∂gaussianDualMultiMeasure (m n) := by
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_dimsMulti_pos hα hprop,
      hdual_ev.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hconc_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n _ hdims hP_dual hP_conc
    have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hdims j).ne'⟩
    have hconc := measureReal_abs_fRdMultiBall_sub_integral_ge_le mode hR_nn (m n)
      (ε := φ / 8) (by positivity)
    rw [hm0 n] at hconc
    have hnot_sub : ¬ ({G : GaussianDualMulti (m n) | φ / 2 ≤ fRdMultiBall mode R (m n) G} ⊆
        {G | φ / 8 ≤ |fRdMultiBall mode R (m n) G -
          ∫ G', fRdMultiBall mode R (m n) G' ∂gaussianDualMultiMeasure (m n)|}) := fun hsub ↦ by
      have := (measureReal_mono (μ := gaussianDualMultiMeasure (m n)) hsub).trans
        (hconc.trans hP_conc.le)
      linarith
    obtain ⟨G₀, hG₀_A, hG₀_nB⟩ := Set.not_subset.mp hnot_sub
    simp only [Set.mem_ofPred_eq, not_le] at hG₀_A hG₀_nB; linarith [(abs_lt.mp hG₀_nB).2]
  have hball : Tendsto (fun n ↦ (matrixChainMeasure (m n) (fun _ ↦ 1)).real
      {W | φ / 8 < fRpMultiBall mode R (m n) W}) atTop (nhds 1) := by
    refine tendsto_measureReal_one_of_one_sub_le (fun n ↦ matrixChainMeasure (m n) (fun _ ↦ 1))
      (fun n ↦ {W | φ / 8 < fRpMultiBall mode R (m n) W})
      (fun n ↦ (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)))
      (by simpa using (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr ha) tendsto_natCast_atTop_atTop)).const_mul (V / (φ / 8) ^ 2)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, eventually_dimsMulti_pos hα hprop, hmean_ev]
      with n hn1 hdims hmean
    have : ∀ j, NeZero (m n j) := fun j ↦ ⟨(hdims j).ne'⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have htail := measureReal_fRpMultiBall_le_sub_le mode hR_nn (m n) (φ / 4) (ε := φ / 8)
      (by positivity)
    have hmpD := measurePreserving_dualMultiMeasEquiv (m n)
    have hint_eq : (∫ G, max 0 (φ / 4 - fRdMultiBall mode R (m n) G)
        ∂gaussianDualMultiMeasure (m n)) = ∫ h, max 0 (φ / 4 - fRdMultiBall mode R (m n)
          (dualMultiOfFlat h)) ∂Measure.pi fun _ : DualMultiIdx (m n) ↦ gaussianReal 0 1 := by
      rw [← hmpD.integral_comp' (fun G ↦ max 0 (φ / 4 - fRdMultiBall mode R (m n) G))]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by dsimp only; rw [dualMultiMeasEquiv_apply])
    have hmean_flat : φ / 4 + φ / 8 ≤ ∫ h, fRdMultiBall mode R (m n) (dualMultiOfFlat h)
        ∂Measure.pi fun _ : DualMultiIdx (m n) ↦ gaussianReal 0 1 := by
      rw [← hmpD.integral_comp' (fRdMultiBall mode R (m n))] at hmean
      simpa only [dualMultiMeasEquiv_apply] using hmean
    have hKpos : (0 : ℝ) < (⟨√V / √(m n 0 : ℝ), by positivity⟩ : ℝ≥0) := by
      change 0 < √V / √(m n 0 : ℝ); rw [hm0 n]; positivity
    have hmgf := integral_max_zero_sub_le_of_lipschitzWith
      (lipschitzWith_fRdMultiBall mode hR_nn (m n)) hKpos (by positivity : 0 < φ / 8) hmean_flat
    have hKsq : (√V / √(m n 0 : ℝ)) ^ 2 = V / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt hV.le, hm0 n, Real.sq_sqrt hn_pos.le]
    have hmgf' : (φ / 8)⁻¹ * ∫ G, max 0 (φ / 4 - fRdMultiBall mode R (m n) G)
          ∂gaussianDualMultiMeasure (m n) ≤ (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)) := by
      rw [hint_eq]
      have hsimp : (φ / 8)⁻¹ * (((√V / √(m n 0 : ℝ)) ^ 2 / (φ / 8)) * Real.exp (-(φ / 8) ^ 2 /
          (2 * (√V / √(m n 0 : ℝ)) ^ 2))) = ((n : ℝ)⁻¹ * (V / (φ / 8) ^ 2)) *
          Real.exp (-a * (n : ℝ)) := by
        rw [hKsq]; dsimp [a]; field_simp [hn_pos.ne', hV.ne', (show φ / 8 ≠ 0 by positivity)]
      exact ((mul_le_mul_of_nonneg_left hmgf (by positivity)).trans_eq hsimp).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity)
          (inv_le_one_of_one_le₀ (by exact_mod_cast hn1))) (Real.exp_pos _).le)
    have hcompl_eq := probReal_compl_eq_one_sub (μ := matrixChainMeasure (m n) (fun _ ↦ 1))
      (measurableSet_le (measurable_fRpMultiBall mode hR_nn (m n)) (measurable_const (a := φ / 8)))
    rw [show {W | fRpMultiBall mode R (m n) W ≤ φ / 8}ᶜ =
        {W | φ / 8 < fRpMultiBall mode R (m n) W} from by ext; simp [not_le]] at hcompl_eq
    have hle_tail : (matrixChainMeasure (m n) (fun _ ↦ 1)).real
        {W | fRpMultiBall mode R (m n) W ≤ φ / 8} ≤ (V / (φ / 8) ^ 2) * Real.exp (-a * (n : ℝ)) :=
      ((by ring : φ / 4 - φ / 8 = φ / 8) ▸ htail).trans hmgf'
    linarith
  exact tendsto_measureReal_fRpMulti_pos_of_ball mode (by positivity : 0 < φ / 8)
    hα hR0 hRsucc hprop hball

/-- **Unconditional multi-layer plain RDT saddle-point injectivity theorem
(`(eq:3layhrd18)`–`(eq:3layhrd20)`):** if `0 < rdtObjectiveMulti mode αHid αLast` (with zero
external convergence or inner-supremum boundedness assumptions) and the `(d + 1)`-layer prefix
is typically injective in `mode`, then the `(d + 2)`-layer Gaussian ReLU network is typically
injective in `mode`. -/
theorem isTypicallyInjectiveByMode_multi_of_rdtObjectiveMulti_pos (mode : InjectivityMode) {d : ℕ}
    {αHid : Fin (d + 1) → ℝ} {αLast : ℝ} (hαHid : ∀ i, 0 < αHid i) (hαLast : 0 < αLast)
    {m : ℕ → Fin (d + 3) → ℕ} (hprop : IsProportionalRegime m (Fin.snoc (Fin.cons 1 αHid) αLast))
    (hPrev : IsTypicallyInjectiveByMode mode (fun n j ↦ m n j.castSucc))
    (hpos : 0 < rdtObjectiveMulti mode αHid αLast) :
    IsTypicallyInjectiveByMode mode m :=
  isTypicallyInjectiveByMode_succ_of_fRpMulti_pos mode
    ((isProportionalRegime_iff m _).mp hprop).1 hPrev
    (tendsto_measureReal_fRpMulti_pos_of_rdtObjectiveMulti_pos mode hαHid hαLast hprop hpos)

end

end Papers.arxiv_2412_19677
