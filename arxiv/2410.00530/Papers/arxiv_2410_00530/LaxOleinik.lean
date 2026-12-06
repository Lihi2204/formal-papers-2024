module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Papers.arxiv_2410_00530.Defs

import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Supersolutions and the Discounted Lax–Oleinik Operator

This module constructs explicit supersolutions of the (discounted) global Eikonal equation when
`lam > 0` or under `(H₀)` when `lam = 0`, defines the discounted Lax–Oleinik operator `T_{lam, ℓ}`
and its monotone limit `T^∞`, characterizes subsolutions via fixed points with vanishing infimum,
proves convergence of iterates to a fixed point, and establishes the multi-step discrete control
formula and telescopic discount identity, following Section 3.1 of Lê and Tapia-García
(`arXiv:2410.00530v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».isRealSupersolution_div_lam`, `isSupersolution_div_lam`,
  `exists_isSupersolution_zero_of_hasCriticalDecaySeq`: Proposition 3.3.
- `Papers.«arxiv-2410.00530».laxOleinikENN`, `laxOleinik`, `laxOleinikInftyENN`,
  `laxOleinikInfty`: operators `T_{lam, ℓ}` and `T^∞`.
- `Papers.«arxiv-2410.00530».isRealSubsolution_iff_laxOleinik_eq_and_isGLB`,
  `isSubsolution_iff_laxOleinikENN_eq_and_iInf`, `laxOleinik_eq_self_and_le_iff_ereal`,
  `laxOleinik_eq_self_and_le_iff`, `exists_laxOleinik_eq_self_not_subsolution_ineq`:
  Proposition 3.4, repaired first equivalence, and counterexample.
- `Papers.«arxiv-2410.00530».laxOleinikENN_laxOleinikInftyENN`,
  `tendsto_toReal_iterate_laxOleinikENN_and_fixedPoint`, `iterate_laxOleinikENN_eq_iInf`,
  `iterate_laxOleinik_eq_iInf`, `discountProd_tele_sum`: Proposition 3.5, multi-step control
  formula, and telescopic discount identity.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`), Section 3.1:
Propositions `\label{prop.super}`, `\label{prop: T subsolution}`, `\label{prop: Tv=v}`, and
equations `\label{oper-T}`, `\label{eq: Tinfty}`, `\label{eq: Tnu}`, `\label{eq: tri equality}`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section Helpers

private lemma iInf_add_div_ennreal {ι : Sort*} (f : ι → ℝ≥0∞) (c : ℝ≥0∞) {D : ℝ≥0∞}
    (hD0 : D ≠ 0) (hDtop : D ≠ ⊤) : ((⨅ i, f i) + c) / D = ⨅ i, (f i + c) / D := by
  refine le_antisymm
    (le_iInf fun i ↦ ENNReal.div_le_div_right (add_le_add (iInf_le f i) le_rfl) D) ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDtop), ← tsub_le_iff_right]
  exact le_iInf fun i ↦ tsub_le_iff_right.2
    ((ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDtop)).1 (iInf_le _ i))

private lemma bddBelow_lax_quotient {X : Type*} [MetricSpace X] {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ u : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (hbdd : BddBelow (range u)) (x : X) :
    BddBelow (range fun y : X ↦ (u y + ℓ x * dist x y) / (1 + lam * dist x y)) := by
  obtain ⟨m, hm⟩ := hbdd; refine ⟨min m 0, ?_⟩; rintro _ ⟨y, rfl⟩
  rw [le_div_iff₀ (by positivity)]
  have hm_u : min m 0 ≤ u y := (min_le_left m 0).trans (hm (mem_range_self y))
  have hmul : min m 0 * (lam * dist x y) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (min_le_right m 0) (mul_nonneg hlam dist_nonneg)
  linarith [mul_nonneg (hℓ x) (dist_nonneg (x := x) (y := y))]

end Helpers

section Supersolutions

variable {X : Type*} [MetricSpace X]

/-! ### Explicit supersolutions for `lam > 0` and under `HasCriticalDecaySeq` -/

/-- When `0 < lam`, `ℓ` is lower semicontinuous, and `IsGLB (range ℓ) 0`, `x ↦ ℓ x / lam` is a
real-valued supersolution of `lam * u + G[u] = ℓ`. -/
theorem isRealSupersolution_div_lam {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    IsRealSupersolution lam ℓ (fun x ↦ ℓ x / lam) := by
  rw [isRealSupersolution_iff]
  refine ⟨?_, ⟨?_, fun b hb ↦ ?_⟩, fun x ↦ by rw [mul_div_cancel₀ _ hlam.ne']; exact le_self_add⟩
  · rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x))
      (a * lam) ((lt_div_iff₀ hlam).1 ha)] with y hy using (lt_div_iff₀ hlam).2 hy
  · rintro _ ⟨x, rfl⟩; exact div_nonneg (hℓ_glb.1 (mem_range_self x)) hlam.le
  · refine nonpos_of_mul_nonpos_left (hℓ_glb.2 ?_) hlam
    rintro _ ⟨x, rfl⟩; exact (le_div_iff₀ hlam).1 (hb (mem_range_self x))

/-- When `0 < lam`, `ℓ` is lower semicontinuous, and `IsGLB (range ℓ) 0`,
`x ↦ ENNReal.ofReal (ℓ x / lam)` satisfies `IsSupersolution lam ℓ`. -/
theorem isSupersolution_div_lam {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    IsSupersolution lam ℓ (fun x ↦ ENNReal.ofReal (ℓ x / lam)) :=
  (isSupersolution_ofReal_iff hlam.le
    (fun x ↦ div_nonneg (hℓ_glb.1 (mem_range_self x)) hlam.le)).2
    (isRealSupersolution_div_lam hlam hℓ_lsc hℓ_glb)

/-- If `ℓ : X → ℝ` is lower semicontinuous, nonnegative, and satisfies `HasCriticalDecaySeq ℓ`,
then the undiscounted global Eikonal equation admits a `[0, +∞]`-valued supersolution. -/
theorem exists_isSupersolution_zero_of_hasCriticalDecaySeq {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    ∃ u : X → ℝ≥0∞, IsSupersolution 0 ℓ u := by
  classical
  by_cases hex0 : ∃ x₀ : X, ℓ x₀ = 0
  · obtain ⟨x₀, hx₀⟩ := hex0; let u : X → ℝ≥0∞ := fun x ↦ if ℓ x = 0 then 0 else ⊤
    refine ⟨u, isSupersolution_iff.2 ⟨?_,
      le_antisymm ((iInf_le u x₀).trans_eq (by simp [u, hx₀])) bot_le, fun x ↦ ?_⟩⟩
    · rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
      by_cases hx : ℓ x = 0
      · simp [u, hx] at ha
      · filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc x)) 0
          (lt_of_le_of_ne (hℓ0 x) (Ne.symm hx))] with z hz
        simp [u, hz.ne', ha.ne_top.lt_top]
    · simp only [ENNReal.ofReal_zero, zero_mul, zero_add]
      by_cases hx : ℓ x = 0
      · simp [hx]
      · rw [globalSlopeENN_of_eq_top (show u x = ⊤ by simp [u, hx])]; exact le_top
  · push Not at hex0
    have hℓ_pos : ∀ x, 0 < ℓ x := fun x ↦ lt_of_le_of_ne (hℓ0 x) (Ne.symm (hex0 x))
    obtain ⟨y, hy_sum, hy_lim⟩ := hasCriticalDecaySeq_iff.1 hH
    let a : ℕ → ℝ := fun k ↦ ℓ (y k) * dist (y k) (y (k + 1))
    have ha0 (k : ℕ) : 0 ≤ a k := mul_nonneg (hℓ0 _) dist_nonneg
    have ha_sum : Summable a := (ENNReal.summable_toReal hy_sum.ne).congr fun k ↦ by
      rw [edist_dist, ← ENNReal.ofReal_mul (hℓ0 _), ENNReal.toReal_ofReal (ha0 k)]
    let tailR : ℕ → ℝ := fun k ↦ ∑' n, a (n + k)
    have htailR_nn (k : ℕ) : 0 ≤ tailR k := tsum_nonneg fun n ↦ ha0 (n + k)
    have htailR_step (k : ℕ) : tailR k = a k + tailR (k + 1) := by
      have hs : Summable fun n ↦ a (n + k) := (summable_nat_add_iff k).2 ha_sum
      dsimp only [tailR]; rw [hs.tsum_eq_zero_add, Nat.zero_add]
      exact congrArg (a k + ·) (tsum_congr fun n ↦ by congr 1; omega)
    let tail : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (tailR k)
    have htail_step (k : ℕ) :
        tail k = ENNReal.ofReal (ℓ (y k)) * edist (y k) (y (k + 1)) + tail (k + 1) := by
      dsimp only [tail]; rw [htailR_step k, ENNReal.ofReal_add (ha0 k) (htailR_nn (k + 1)),
        edist_dist, ENNReal.ofReal_mul (hℓ0 _)]
    have htail_anti : Antitone tail :=
      antitone_nat_of_succ_le fun k ↦ (htail_step k).symm ▸ le_add_self
    let u : X → ℝ≥0∞ := fun x ↦ ⨅ j : {j : ℕ // y j = x}, tail j.1
    have hu_le (k : ℕ) : u (y k) ≤ tail k :=
      iInf_le (fun j : {j : ℕ // y j = y k} ↦ tail j.1) ⟨k, rfl⟩
    have hu_not_mem {x : X} (hx : x ∉ range y) : u x = ⊤ :=
      eq_top_iff.2 (le_iInf fun j ↦ (hx ⟨j.1, j.2⟩).elim)
    refine ⟨u, isSupersolution_iff.2 ⟨?_, ?_, fun x ↦ ?_⟩⟩
    · rw [lowerSemicontinuous_iff]; intro z; rw [lowerSemicontinuousAt_iff]; intro b hb
      obtain ⟨K, hK⟩ := eventually_atTop.1 (hy_lim.eventually (gt_mem_nhds (half_pos (hℓ_pos z))))
      let S : Finset X := ((Finset.range K).image y).erase z
      filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hℓ_lsc z))
        (ℓ z / 2) (half_lt_self (hℓ_pos z)),
        S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [S])] with w hw1 hw2
      by_cases hwz : w = z
      · exact hwz ▸ hb
      · have hnot : w ∉ range y := by
          rintro ⟨k, rfl⟩
          have hkK : k < K := by by_contra! hge; exact (not_lt_of_ge hw1.le) (hK k hge)
          exact hw2 (Finset.mem_coe.2 (Finset.mem_erase.2
            ⟨hwz, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkK, rfl⟩⟩))
        rw [hu_not_mem hnot]; exact hb.ne_top.lt_top
    · have hlim0 : Tendsto tail atTop (𝓝 0) := by
        simpa [tail, tailR, Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_sum_nat_add a)
      exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0
        (Eventually.of_forall fun k ↦ (iInf_le u (y k)).trans (hu_le k))) bot_le
    · simp only [ENNReal.ofReal_zero, zero_mul, zero_add]
      by_cases hx : x ∈ range y
      · obtain ⟨K, hK⟩ := eventually_atTop.1 (hy_lim.eventually (gt_mem_nhds (hℓ_pos x)))
        let F : Finset ℕ := (Finset.range K).filter fun j ↦ y j = x
        have hmemF {j : ℕ} (hj : y j = x) : j ∈ F := Finset.mem_filter.2 ⟨Finset.mem_range.2
          (by by_contra! hge; exact (lt_irrefl (ℓ x)) (hj ▸ hK j hge)), hj⟩
        obtain ⟨j₀, hj₀⟩ := hx; let km : ℕ := F.max' ⟨j₀, hmemF hj₀⟩
        have hkm_eq : y km = x := (Finset.mem_filter.1 (F.max'_mem ⟨j₀, hmemF hj₀⟩)).2
        have hux : u x = tail km := le_antisymm
          (hkm_eq ▸ hu_le km) (le_iInf fun j ↦ htail_anti (F.le_max' j.1 (hmemF j.2)))
        have hne : y (km + 1) ≠ x := fun heq ↦
          absurd (F.le_max' (km + 1) (hmemF heq)) (Nat.not_succ_le_self km)
        have hsum_le : ENNReal.ofReal (ℓ (y km)) * edist (y km) (y (km + 1)) + u (y (km + 1)) ≤
            u x := by rw [hux, htail_step km]; exact add_le_add le_rfl (hu_le (km + 1))
        have hub_ne : u (y (km + 1)) ≠ ⊤ := ((hu_le (km + 1)).trans_lt ENNReal.ofReal_lt_top).ne
        have hge : ENNReal.ofReal (ℓ (y km)) * edist (y km) (y (km + 1)) ≤ u x - u (y (km + 1)) :=
          (ENNReal.add_sub_cancel_right hub_ne).symm.trans_le
            (tsub_le_tsub_right hsum_le (u (y (km + 1))))
        have hf_eq : ENNReal.ofReal (ℓ x) =
            (ENNReal.ofReal (ℓ (y km)) * edist (y km) (y (km + 1))) / edist x (y (km + 1)) := by
          rw [hkm_eq, ENNReal.mul_div_cancel_right (edist_pos.2 hne.symm).ne' (edist_ne_top _ _)]
        exact (hf_eq.trans_le (ENNReal.div_le_div_right hge _)).trans
          (div_edist_le_globalSlopeENN u hne)
      · rw [globalSlopeENN_of_eq_top (hu_not_mem hx)]; exact le_top
end Supersolutions

section LaxOleinikDefs

variable {X : Type*} [MetricSpace X]

/-! ### Discounted Lax–Oleinik operator `T_{lam, ℓ}` and asymptotic operator `T^∞` -/

/-- Discounted Lax–Oleinik operator `T_{lam, ℓ}` on `[0, +∞]`-valued functions. -/
noncomputable def laxOleinikENN (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ y : X, (u y + ENNReal.ofReal (ℓ x) * edist x y) / (1 + ENNReal.ofReal lam * edist x y)
theorem laxOleinikENN_def (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) :
    laxOleinikENN lam ℓ u x = ⨅ y : X, (u y + ENNReal.ofReal (ℓ x) * edist x y) /
      (1 + ENNReal.ofReal lam * edist x y) := by rfl

/-- Discounted Lax–Oleinik operator `T_{lam, ℓ}` on finite real-valued functions `u : X → ℝ`. -/
noncomputable def laxOleinik (lam : ℝ) (ℓ u : X → ℝ) (x : X) : ℝ :=
  ⨅ y : X, (u y + ℓ x * dist x y) / (1 + lam * dist x y)
theorem laxOleinik_def (lam : ℝ) (ℓ u : X → ℝ) (x : X) :
    laxOleinik lam ℓ u x = ⨅ y : X, (u y + ℓ x * dist x y) / (1 + lam * dist x y) := by rfl

/-- Asymptotic discounted Lax–Oleinik operator `T^∞` on `[0, +∞]`-valued functions. -/
noncomputable def laxOleinikInftyENN (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ n : ℕ, (laxOleinikENN lam ℓ)^[n] u x
theorem laxOleinikInftyENN_def (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) :
    laxOleinikInftyENN lam ℓ u x = ⨅ n : ℕ, (laxOleinikENN lam ℓ)^[n] u x := by rfl

/-- Asymptotic discounted Lax–Oleinik operator `T^∞` on real-valued functions `u : X → ℝ`. -/
noncomputable def laxOleinikInfty (lam : ℝ) (ℓ u : X → ℝ) (x : X) : ℝ :=
  (laxOleinikInftyENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) x).toReal
theorem laxOleinikInfty_def (lam : ℝ) (ℓ u : X → ℝ) (x : X) :
    laxOleinikInfty lam ℓ u x =
      (laxOleinikInftyENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) x).toReal := by rfl

theorem laxOleinikENN_le_apply (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x y : X) :
    laxOleinikENN lam ℓ u x ≤
      (u y + ENNReal.ofReal (ℓ x) * edist x y) / (1 + ENNReal.ofReal lam * edist x y) := iInf_le _ y
theorem laxOleinikENN_le_self (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) :
    laxOleinikENN lam ℓ u x ≤ u x := (laxOleinikENN_le_apply lam ℓ u x x).trans_eq (by simp)
theorem laxOleinikENN_mono {lam : ℝ} {ℓ : X → ℝ} {u w : X → ℝ≥0∞} (h : u ≤ w) :
    laxOleinikENN lam ℓ u ≤ laxOleinikENN lam ℓ w := fun x ↦ by
  rw [laxOleinikENN_def, laxOleinikENN_def]
  exact iInf_mono fun y ↦ ENNReal.div_le_div_right (add_le_add (h y) le_rfl) _
theorem iterate_laxOleinikENN_mono {lam : ℝ} {ℓ : X → ℝ} {u w : X → ℝ≥0∞} (h : u ≤ w) (n : ℕ) :
    (laxOleinikENN lam ℓ)^[n] u ≤ (laxOleinikENN lam ℓ)^[n] w := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using laxOleinikENN_mono ih
theorem iterate_laxOleinikENN_antitone (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) :
    Antitone (fun n ↦ (laxOleinikENN lam ℓ)^[n] u x) := antitone_nat_of_succ_le fun n ↦ by
  simpa only [Function.iterate_succ_apply'] using
    laxOleinikENN_le_self lam ℓ ((laxOleinikENN lam ℓ)^[n] u) x

/-- Pointwise convergence of `(laxOleinikENN lam ℓ)^[n] u x` to `laxOleinikInftyENN lam ℓ u x`. -/
theorem tendsto_iterate_laxOleinikENN (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) :
    Tendsto (fun n ↦ (laxOleinikENN lam ℓ)^[n] u x) atTop (𝓝 (laxOleinikInftyENN lam ℓ u x)) :=
  tendsto_atTop_iInf (iterate_laxOleinikENN_antitone lam ℓ u x)
theorem laxOleinikInftyENN_le_iterate (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (n : ℕ) (x : X) :
    laxOleinikInftyENN lam ℓ u x ≤ (laxOleinikENN lam ℓ)^[n] u x :=
  iInf_le (fun m ↦ (laxOleinikENN lam ℓ)^[m] u x) n
theorem laxOleinikInftyENN_le_self (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (x : X) :
    laxOleinikInftyENN lam ℓ u x ≤ u x := laxOleinikInftyENN_le_iterate lam ℓ u 0 x
theorem laxOleinikInftyENN_mono {lam : ℝ} {ℓ : X → ℝ} {u w : X → ℝ≥0∞} (h : u ≤ w) :
    laxOleinikInftyENN lam ℓ u ≤ laxOleinikInftyENN lam ℓ w := fun x ↦
  iInf_mono fun n ↦ iterate_laxOleinikENN_mono h n x

/-- If `u : X → ℝ≥0∞` is proper (`∃ y, u y ≠ ⊤`), then `laxOleinikENN lam ℓ u` is finite. -/
theorem laxOleinikENN_lt_top_of_exists_ne_top {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hproper : ∃ y, u y ≠ ⊤) (x : X) : laxOleinikENN lam ℓ u x < ⊤ := by
  obtain ⟨y, hy⟩ := hproper
  have h1 : (1 : ℝ≥0∞) ≤ 1 + ENNReal.ofReal lam * edist x y := le_self_add
  exact ((laxOleinikENN_le_apply lam ℓ u x y).trans
    (ENNReal.div_le_of_le_mul (by simpa using mul_le_mul_of_nonneg_left h1 zero_le))).trans_lt
    (ENNReal.add_lt_top.2 ⟨hy.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top (edist_lt_top x y)⟩)
theorem iterate_laxOleinikENN_succ_lt_top {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hproper : ∃ y, u y ≠ ⊤) (n : ℕ) (x : X) : (laxOleinikENN lam ℓ)^[n + 1] u x < ⊤ :=
  (iterate_laxOleinikENN_antitone lam ℓ u x (Nat.succ_le_succ (Nat.zero_le n))).trans_lt
    (laxOleinikENN_lt_top_of_exists_ne_top hproper x)
theorem laxOleinikInftyENN_lt_top {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hproper : ∃ y, u y ≠ ⊤) (x : X) : laxOleinikInftyENN lam ℓ u x < ⊤ :=
  (laxOleinikInftyENN_le_iterate lam ℓ u 1 x).trans_lt
    (laxOleinikENN_lt_top_of_exists_ne_top hproper x)
theorem iInf_laxOleinikENN_eq_zero {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hu : (⨅ x, u x) = 0) : (⨅ x, laxOleinikENN lam ℓ u x) = 0 :=
  le_antisymm ((iInf_mono (laxOleinikENN_le_self lam ℓ u)).trans_eq hu) bot_le
theorem laxOleinik_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (x : X) : 0 ≤ laxOleinik lam ℓ u x := by
  have : Nonempty X := ⟨x⟩; rw [laxOleinik_def]
  exact le_ciInf fun y ↦
    div_nonneg (add_nonneg (hu y) (mul_nonneg (hℓ x) dist_nonneg)) (by positivity)
private lemma iterate_laxOleinik_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (n : ℕ) (x : X) : 0 ≤ (laxOleinik lam ℓ)^[n] u x := by
  induction n generalizing x with
  | zero => exact hu x
  | succ m ihm => rw [Function.iterate_succ_apply']; exact laxOleinik_nonneg hlam hℓ ihm x

/-- Bridge between `laxOleinik` and `laxOleinikENN` for nonnegative data and candidate. -/
theorem ofReal_laxOleinik {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (x : X) :
    ENNReal.ofReal (laxOleinik lam ℓ u x) =
      laxOleinikENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) x := by
  have : Nonempty X := ⟨x⟩
  have hterm (y : X) : ENNReal.ofReal ((u y + ℓ x * dist x y) / (1 + lam * dist x y)) =
      (ENNReal.ofReal (u y) + ENNReal.ofReal (ℓ x) * edist x y) /
        (1 + ENNReal.ofReal lam * edist x y) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_add (hu y) (mul_nonneg (hℓ x) dist_nonneg),
      ENNReal.ofReal_add zero_le_one (mul_nonneg hlam dist_nonneg), ENNReal.ofReal_one,
      edist_dist, ENNReal.ofReal_mul (hℓ x), ENNReal.ofReal_mul hlam]
  have hbdd := bddBelow_lax_quotient hlam hℓ ⟨0, by rintro _ ⟨y, rfl⟩; exact hu y⟩ x
  rw [laxOleinikENN_def]; simp only [← hterm]
  refine le_antisymm (le_iInf fun y ↦ ENNReal.ofReal_le_ofReal (by
    rw [laxOleinik_def]; exact ciInf_le hbdd y)) ?_
  set I := ⨅ y : X, ENNReal.ofReal ((u y + ℓ x * dist x y) / (1 + lam * dist x y))
  have hI_ne : I ≠ ⊤ := ((iInf_le _ x).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal hI_ne]; refine ENNReal.ofReal_le_ofReal (by
    rw [laxOleinik_def]; refine le_ciInf fun y ↦ (ENNReal.ofReal_le_ofReal_iff
      (div_nonneg (add_nonneg (hu y) (mul_nonneg (hℓ x) dist_nonneg)) (by positivity))).1 ?_
    rw [ENNReal.ofReal_toReal hI_ne]; exact iInf_le _ y)
theorem laxOleinik_le_apply {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hbdd : BddBelow (range u)) (x y : X) :
    laxOleinik lam ℓ u x ≤ (u y + ℓ x * dist x y) / (1 + lam * dist x y) := by
  rw [laxOleinik_def]; exact ciInf_le (bddBelow_lax_quotient hlam hℓ hbdd x) y
theorem laxOleinik_le_self {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hbdd : BddBelow (range u)) (x : X) :
    laxOleinik lam ℓ u x ≤ u x := (laxOleinik_le_apply hlam hℓ hbdd x x).trans_eq (by simp)
theorem laxOleinik_mono {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u w : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hbdd : BddBelow (range u)) (h : u ≤ w) :
    laxOleinik lam ℓ u ≤ laxOleinik lam ℓ w := fun x ↦ by
  have : Nonempty X := ⟨x⟩; rw [laxOleinik_def]
  exact le_ciInf fun y ↦ (laxOleinik_le_apply hlam hℓ hbdd x y).trans
    (div_le_div_of_nonneg_right (add_le_add (h y) le_rfl) (by positivity))
theorem laxOleinikInfty_nonneg (lam : ℝ) (ℓ u : X → ℝ) (x : X) :
    0 ≤ laxOleinikInfty lam ℓ u x := ENNReal.toReal_nonneg
theorem ofReal_laxOleinikInfty (lam : ℝ) (ℓ u : X → ℝ) (x : X) :
    ENNReal.ofReal (laxOleinikInfty lam ℓ u x) =
      laxOleinikInftyENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) x := by
  rw [laxOleinikInfty_def,
    ENNReal.ofReal_toReal (laxOleinikInftyENN_lt_top ⟨x, ENNReal.ofReal_ne_top⟩ x).ne]
theorem laxOleinikInfty_le_self (lam : ℝ) (ℓ : X → ℝ) {u : X → ℝ} (hu : ∀ x, 0 ≤ u x) (x : X) :
    laxOleinikInfty lam ℓ u x ≤ u x :=
  (ENNReal.ofReal_le_ofReal_iff (hu x)).1
    ((ofReal_laxOleinikInfty lam ℓ u x).trans_le (laxOleinikInftyENN_le_self lam ℓ _ x))
theorem laxOleinikInfty_mono (lam : ℝ) (ℓ : X → ℝ) {u w : X → ℝ} (h : u ≤ w) :
    laxOleinikInfty lam ℓ u ≤ laxOleinikInfty lam ℓ w := fun x ↦
  ENNReal.toReal_mono (laxOleinikInftyENN_lt_top ⟨x, ENNReal.ofReal_ne_top⟩ x).ne
    (laxOleinikInftyENN_mono (fun y ↦ ENNReal.ofReal_le_ofReal (h y)) x)
end LaxOleinikDefs

section SubsolutionCharacterization
variable {X : Type*} [MetricSpace X]

/-! ### Subsolution fixed-point characterization and non-equivalence counterexample -/

/-- For `0 ≤ lam`, nonnegative `ℓ`, and lower-bounded `u : X → ℝ`, `laxOleinik lam ℓ u = u` and
`∀ x, lam * u x ≤ ℓ x` hold iff `(lam * u x : EReal) + G[u](x) ≤ ℓ x` for all `x`. -/
theorem laxOleinik_eq_self_and_le_iff_ereal {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hbdd : BddBelow (range u)) :
    (laxOleinik lam ℓ u = u ∧ ∀ x, lam * u x ≤ ℓ x) ↔
      ∀ x, ((lam * u x : ℝ) : EReal) + (globalSlope (fun y ↦ (u y : EReal)) x : EReal) ≤
        (ℓ x : EReal) := by
  refine ⟨fun ⟨hT, hle⟩ x ↦ ?_, fun h ↦ ?_⟩
  · have hc : 0 ≤ ℓ x - lam * u x := sub_nonneg.2 (hle x)
    have hsl := (globalSlope_coe_le_iff hc).2 fun y ↦ by
      have hy := (congrFun hT x).symm.trans_le (laxOleinik_le_apply hlam hℓ hbdd x y)
      linarith [(le_div_iff₀ (by positivity : 0 < 1 + lam * dist x y)).1 hy]
    have hsl_ne : globalSlope (fun y ↦ (u y : EReal)) x ≠ ⊤ :=
      (hsl.trans_lt ENNReal.ofReal_lt_top).ne
    have hreal := (ENNReal.ofReal_le_ofReal_iff hc).1 ((ENNReal.ofReal_toReal hsl_ne).trans_le hsl)
    rw [← EReal.coe_ennreal_toReal hsl_ne, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  · have hpair : ∀ x, lam * u x ≤ ℓ x ∧
        globalSlope (fun y ↦ (u y : EReal)) x ≤ ENNReal.ofReal (ℓ x - lam * u x) := fun x ↦ by
      have hx := h x
      have hle_x : lam * u x ≤ ℓ x := EReal.coe_le_coe_iff.1
        ((le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans hx)
      have hsl_ne : globalSlope (fun y ↦ (u y : EReal)) x ≠ ⊤ := fun htop ↦ by
        rw [htop, EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hx
        exact absurd hx (not_le_of_gt (EReal.coe_lt_top _))
      rw [← EReal.coe_ennreal_toReal hsl_ne, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      exact ⟨hle_x, (ENNReal.ofReal_toReal hsl_ne).symm.trans_le
        (ENNReal.ofReal_le_ofReal (by linarith))⟩
    refine ⟨funext fun x ↦ le_antisymm (laxOleinik_le_self hlam hℓ hbdd x) ?_, fun x ↦ (hpair x).1⟩
    have : Nonempty X := ⟨x⟩; rw [laxOleinik_def]
    refine le_ciInf fun y ↦ (le_div_iff₀ (by positivity)).2 ?_
    linarith [(globalSlope_coe_le_iff (sub_nonneg.2 (hpair x).1)).1 (hpair x).2 y]

/-- For `0 ≤ lam` and nonnegative `ℓ, u : X → ℝ`, `laxOleinik lam ℓ u = u` together with
`∀ x, lam * u x ≤ ℓ x` holds iff `ENNReal.ofReal (lam * u x) + G[u](x) ≤ ENNReal.ofReal (ℓ x)`. -/
theorem laxOleinik_eq_self_and_le_iff {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) :
    (laxOleinik lam ℓ u = u ∧ ∀ x, lam * u x ≤ ℓ x) ↔
      ∀ x, ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (u y : EReal)) x ≤
        ENNReal.ofReal (ℓ x) := by
  rw [laxOleinik_eq_self_and_le_iff_ereal hlam hℓ ⟨0, by rintro _ ⟨y, rfl⟩; exact hu y⟩]
  refine forall_congr' fun x ↦ ?_
  have hlu_eq : ((ENNReal.ofReal (lam * u x) : ℝ≥0∞) : EReal) = ((lam * u x : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hlam (hu x))]
  have hℓ_eq : ((ENNReal.ofReal (ℓ x) : ℝ≥0∞) : EReal) = (ℓ x : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hℓ x)]
  rw [← hlu_eq, ← hℓ_eq, ← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]

/-- For nonnegative `ℓ` and lower-bounded `u`, `laxOleinik 0 ℓ u = u` iff `G[u](x) ≤ ℓ x`. -/
theorem laxOleinik_zero_eq_self_iff {ℓ u : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (hbdd : BddBelow (range u)) :
    laxOleinik 0 ℓ u = u ↔ ∀ x, globalSlope (fun y ↦ (u y : EReal)) x ≤ ENNReal.ofReal (ℓ x) := by
  have h := laxOleinik_eq_self_and_le_iff_ereal (le_rfl : (0 : ℝ) ≤ 0) hℓ hbdd
  simp only [zero_mul, hℓ, implies_true, and_true, EReal.coe_zero, zero_add] at h
  rw [h]; refine forall_congr' fun x ↦ ?_
  have hℓ_eq : ((ENNReal.ofReal (ℓ x) : ℝ≥0∞) : EReal) = (ℓ x : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left (hℓ x)]
  rw [← hℓ_eq, EReal.coe_ennreal_le_coe_ennreal_iff]

/-- For `0 ≤ lam` and nonnegative `ℓ`, `u : X → ℝ` satisfies `IsRealSubsolution lam ℓ u` if and
only if `laxOleinik lam ℓ u = u` and `IsGLB (range u) 0`. -/
theorem isRealSubsolution_iff_laxOleinik_eq_and_isGLB {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) :
    IsRealSubsolution lam ℓ u ↔ laxOleinik lam ℓ u = u ∧ IsGLB (range u) 0 := by
  refine ⟨fun hu ↦ ⟨((laxOleinik_eq_self_and_le_iff hlam hℓ hu.nonneg).2
    (isRealSubsolution_iff.1 hu).2).1, (isRealSubsolution_iff.1 hu).1⟩, fun ⟨hT, hglb⟩ ↦ ?_⟩
  have hu0 : ∀ x, 0 ≤ u x := fun x ↦ hglb.1 (mem_range_self x)
  have hbdd : BddBelow (range u) := ⟨0, hglb.1⟩
  refine isRealSubsolution_iff.2
    ⟨hglb, (laxOleinik_eq_self_and_le_iff hlam hℓ hu0).1 ⟨hT, fun x ↦ ?_⟩⟩
  by_cases hall : ∀ y, u x ≤ u y
  · rw [le_antisymm (hglb.2 (by rintro _ ⟨y, rfl⟩; exact hall y)) (hu0 x), mul_zero]; exact hℓ x
  · push Not at hall; obtain ⟨y, hy⟩ := hall
    have hd_pos : 0 < dist x y := dist_pos.2 fun hxy ↦ (lt_irrefl (u x)) (hxy ▸ hy)
    have hmul := (le_div_iff₀ (by positivity : 0 < 1 + lam * dist x y)).1
      ((congrFun hT x).symm.trans_le (laxOleinik_le_apply hlam hℓ hbdd x y))
    linarith [pos_of_mul_pos_left (show 0 < (ℓ x - lam * u x) * dist x y by linarith) hd_pos.le]

/-- For `0 ≤ lam` and nonnegative `ℓ`, `u : X → ℝ≥0∞` satisfies `IsSubsolution lam ℓ u` if and
only if `laxOleinikENN lam ℓ u = u` and `(⨅ x, u x) = 0`. -/
theorem isSubsolution_iff_laxOleinikENN_eq_and_iInf {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞} :
    IsSubsolution lam ℓ u ↔ laxOleinikENN lam ℓ u = u ∧ (⨅ x, u x) = 0 := by
  refine ⟨fun hu ↦ ?_, fun ⟨hT, hinf⟩ ↦ ?_⟩
  · have hreal := (isRealSubsolution_iff_laxOleinik_eq_and_isGLB hlam hℓ).1
      (hu.isRealSubsolution_toReal hlam)
    have hu_eq : (fun y ↦ ENNReal.ofReal (u y).toReal) = u :=
      funext fun y ↦ ENNReal.ofReal_toReal (hu.ne_top y)
    refine ⟨funext fun x ↦ ?_, (isSubsolution_iff.1 hu).1⟩
    rw [← hu_eq, ← ofReal_laxOleinik hlam hℓ (u := fun y ↦ (u y).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) x, hreal.1]
  · obtain ⟨y₀, hy₀⟩ := iInf_lt_iff.1 (hinf ▸ ENNReal.zero_lt_top : (⨅ x, u x) < ⊤)
    have hfin : ∀ x, u x ≠ ⊤ := fun x ↦
      congrFun hT x ▸ (laxOleinikENN_lt_top_of_exists_ne_top ⟨y₀, hy₀.ne⟩ x).ne
    let w : X → ℝ := fun x ↦ (u x).toReal
    have hu_eq : (fun y ↦ ENNReal.ofReal (w y)) = u :=
      funext fun y ↦ ENNReal.ofReal_toReal (hfin y)
    have hglb : IsGLB (range w) 0 := ⟨by rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_nonneg,
      fun b hb ↦ by
        by_contra! hb0; exact (not_le_of_gt (ENNReal.ofReal_pos.2 hb0)) (hinf ▸ le_iInf fun x ↦
          ENNReal.ofReal_toReal (hfin x) ▸ ENNReal.ofReal_le_ofReal (hb (mem_range_self x)))⟩
    have hT_real : laxOleinik lam ℓ w = w := funext fun x ↦ by
      have h1 := ofReal_laxOleinik hlam hℓ (u := w) (fun _ ↦ ENNReal.toReal_nonneg) x
      rw [hu_eq, hT, ← ENNReal.ofReal_toReal (hfin x)] at h1
      have hnn := laxOleinik_nonneg hlam hℓ (u := w) (fun _ ↦ ENNReal.toReal_nonneg) x
      rw [← ENNReal.toReal_ofReal hnn, h1, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [← hu_eq]; exact (isSubsolution_ofReal_iff hlam (fun _ ↦ ENNReal.toReal_nonneg)).2
      ((isRealSubsolution_iff_laxOleinik_eq_and_isGLB hlam hℓ).2 ⟨hT_real, hglb⟩)

/-- On the two-point metric space `{0, 1} ⊂ ℝ` with `lam = 1`, there exist continuous nonnegative
`ℓ` with `IsGLB (range ℓ) 0` and continuous nonnegative `u` satisfying `laxOleinik 1 ℓ u = u`
while failing `1 * u x + G[u](x) ≤ ℓ x` at `x = 0` (in both `ℝ≥0∞` and `EReal`). -/
theorem exists_laxOleinik_eq_self_not_subsolution_ineq :
    ∃ (ℓ u : ({0, 1} : Set ℝ) → ℝ), Continuous ℓ ∧ LowerSemicontinuous ℓ ∧ IsGLB (range ℓ) 0 ∧
      Continuous u ∧ (∀ x, 0 ≤ u x) ∧ laxOleinik 1 ℓ u = u ∧
      ¬ (∀ x, ENNReal.ofReal (1 * u x) + globalSlope (fun y ↦ (u y : EReal)) x ≤
          ENNReal.ofReal (ℓ x)) ∧
      ¬ (∀ x, ((1 * u x : ℝ) : EReal) + (globalSlope (fun y ↦ (u y : EReal)) x : EReal) ≤
          (ℓ x : EReal)) := by
  let S : Set ℝ := {0, 1}; let x₀ : S := ⟨0, by simp [S]⟩; let x₁ : S := ⟨1, by simp [S]⟩
  have hcases (y : S) : y = x₀ ∨ y = x₁ :=
    y.2.imp Subtype.ext fun h1 ↦ Subtype.ext (mem_singleton_iff.1 h1)
  have hd01 : dist x₀ x₁ = 1 := by simp [x₀, x₁, Subtype.dist_eq]
  have hd10 : dist x₁ x₀ = 1 := by rw [dist_comm, hd01]
  let ℓ : S → ℝ := fun x ↦ 10 * x.1; let u : S → ℝ := fun x ↦ 1 + x.1
  have hℓ_cont : Continuous ℓ := continuous_const.mul continuous_subtype_val
  have hu_cont : Continuous u := continuous_const.add continuous_subtype_val
  have hx_nn (x : S) : 0 ≤ x.1 := by rcases hcases x with rfl | rfl <;> norm_num [x₀, x₁]
  have hℓ_glb : IsGLB (range ℓ) 0 := ⟨by
      rintro _ ⟨x, rfl⟩; exact mul_nonneg (by norm_num) (hx_nn x),
    fun b hb ↦ by simpa [ℓ, x₀] using hb ⟨x₀, rfl⟩⟩
  have hu_nn (x : S) : 0 ≤ u x := by have := hx_nn x; dsimp [u]; linarith
  have hT : laxOleinik 1 ℓ u = u := funext fun x ↦ by
    refine le_antisymm (laxOleinik_le_self zero_le_one
      (fun y ↦ hℓ_glb.1 (mem_range_self y)) ⟨0, by rintro _ ⟨y, rfl⟩; exact hu_nn y⟩ x) ?_
    have : Nonempty S := ⟨x⟩; rw [laxOleinik_def]; refine le_ciInf fun y ↦ ?_
    rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
    · simp [ℓ, u, x₀]
    · norm_num [ℓ, u, x₀, x₁, hd01]
    · norm_num [ℓ, u, x₀, x₁, hd10]
    · simp [ℓ, u, x₁]
  refine ⟨ℓ, u, hℓ_cont, hℓ_cont.lowerSemicontinuous, hℓ_glb, hu_cont, hu_nn, hT,
    fun hall ↦ ?_, fun hall ↦ ?_⟩
  · have h := hall x₀; simp only [ℓ, u, x₀, add_zero, one_mul, mul_zero, ENNReal.ofReal_one,
      ENNReal.ofReal_zero, nonpos_iff_eq_zero, add_eq_zero] at h; exact one_ne_zero h.1
  · have h0 : ((1 : ℝ) : EReal) ≤
        ((1 * u x₀ : ℝ) : EReal) + (globalSlope (fun y ↦ (u y : EReal)) x₀ : EReal) := by
      have hu0 : (1 * u x₀ : ℝ) = 1 := by simp [u, x₀]
      rw [hu0]; exact le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
    have hle := h0.trans (hall x₀)
    simp only [ℓ, x₀, mul_zero, EReal.coe_le_coe_iff] at hle; norm_num at hle
end SubsolutionCharacterization

section FixedPointAndControlFormula
variable {X : Type*} [MetricSpace X]

/-- For any `lam : ℝ`, `ℓ : X → ℝ`, and `u : X → ℝ≥0∞`, `laxOleinikInftyENN lam ℓ u` is a fixed
point of `laxOleinikENN lam ℓ`. -/
theorem laxOleinikENN_laxOleinikInftyENN (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) :
    laxOleinikENN lam ℓ (laxOleinikInftyENN lam ℓ u) = laxOleinikInftyENN lam ℓ u := by
  funext x; rw [laxOleinikENN_def]
  have hstep (y : X) : (laxOleinikInftyENN lam ℓ u y + ENNReal.ofReal (ℓ x) * edist x y) /
      (1 + ENNReal.ofReal lam * edist x y) =
      ⨅ n : ℕ, ((laxOleinikENN lam ℓ)^[n] u y + ENNReal.ofReal (ℓ x) * edist x y) /
        (1 + ENNReal.ofReal lam * edist x y) := by
    rw [laxOleinikInftyENN_def]
    exact iInf_add_div_ennreal _ _ (zero_lt_one.trans_le le_self_add).ne'
      (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (edist_lt_top x y)⟩).ne
  simp only [hstep]; rw [iInf_comm]
  have hiter (n : ℕ) : (⨅ y : X, ((laxOleinikENN lam ℓ)^[n] u y +
      ENNReal.ofReal (ℓ x) * edist x y) / (1 + ENNReal.ofReal lam * edist x y)) =
      (laxOleinikENN lam ℓ)^[n + 1] u x := by rw [Function.iterate_succ_apply', laxOleinikENN_def]
  simp only [hiter, laxOleinikInftyENN_def]
  refine le_antisymm (le_iInf fun n ↦ ?_) (le_iInf fun n ↦ iInf_le _ (n + 1))
  rcases n with _ | n
  · exact (iInf_le _ 0).trans (laxOleinikENN_le_self lam ℓ u x)
  · exact iInf_le _ n

/-- For `0 ≤ lam`, nonnegative `ℓ`, and proper `u`, the `.toReal` iterates converge pointwise to
`v x := (laxOleinikInftyENN lam ℓ u x).toReal`, which satisfies `laxOleinik lam ℓ v = v`. -/
theorem tendsto_toReal_iterate_laxOleinikENN_and_fixedPoint {lam : ℝ} (hlam : 0 ≤ lam)
    {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞} (hproper : ∃ y, u y ≠ ⊤) :
    (∀ x, Tendsto (fun n ↦ ((laxOleinikENN lam ℓ)^[n] u x).toReal) atTop
      (𝓝 ((laxOleinikInftyENN lam ℓ u x).toReal))) ∧
      laxOleinik lam ℓ (fun x ↦ (laxOleinikInftyENN lam ℓ u x).toReal) =
        fun x ↦ (laxOleinikInftyENN lam ℓ u x).toReal := by
  refine ⟨fun x ↦ (ENNReal.tendsto_toReal (laxOleinikInftyENN_lt_top hproper x).ne).comp
    (tendsto_iterate_laxOleinikENN lam ℓ u x), ?_⟩
  let v : X → ℝ := fun x ↦ (laxOleinikInftyENN lam ℓ u x).toReal
  have hv_ofReal : (fun y ↦ ENNReal.ofReal (v y)) = laxOleinikInftyENN lam ℓ u :=
    funext fun y ↦ ENNReal.ofReal_toReal (laxOleinikInftyENN_lt_top hproper y).ne
  funext x; have h1 := ofReal_laxOleinik hlam hℓ (u := v) (fun _ ↦ ENNReal.toReal_nonneg) x
  rw [hv_ofReal, laxOleinikENN_laxOleinikInftyENN, ← hv_ofReal] at h1
  have hnn := laxOleinik_nonneg hlam hℓ (u := v) (fun _ ↦ ENNReal.toReal_nonneg) x
  rw [← ENNReal.toReal_ofReal hnn, h1, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
theorem ofReal_iterate_laxOleinik {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (n : ℕ) (x : X) :
    ENNReal.ofReal ((laxOleinik lam ℓ)^[n] u x) =
      (laxOleinikENN lam ℓ)^[n] (fun y ↦ ENNReal.ofReal (u y)) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ofReal_laxOleinik hlam hℓ (iterate_laxOleinik_nonneg hlam hℓ hu n) x]
    congr 1; funext y; exact ih y

/-- Pointwise convergence of `(laxOleinik lam ℓ)^[n] u x` to `laxOleinikInfty lam ℓ u x`. -/
theorem tendsto_iterate_laxOleinik {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (x : X) :
    Tendsto (fun n ↦ (laxOleinik lam ℓ)^[n] u x) atTop (𝓝 (laxOleinikInfty lam ℓ u x)) := by
  refine ((tendsto_toReal_iterate_laxOleinikENN_and_fixedPoint hlam hℓ
    ⟨x, ENNReal.ofReal_ne_top⟩).1 x).congr fun n ↦ ?_
  rw [← ofReal_iterate_laxOleinik hlam hℓ hu n x,
    ENNReal.toReal_ofReal (iterate_laxOleinik_nonneg hlam hℓ hu n x)]

/-- Fixed-point property `laxOleinik lam ℓ (laxOleinikInfty lam ℓ u) = laxOleinikInfty lam ℓ u`. -/
theorem laxOleinik_laxOleinikInfty {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (u : X → ℝ) :
    laxOleinik lam ℓ (laxOleinikInfty lam ℓ u) = laxOleinikInfty lam ℓ u := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    exact (tendsto_toReal_iterate_laxOleinikENN_and_fixedPoint hlam hℓ
      ⟨x₀, ENNReal.ofReal_ne_top⟩).2
  · rw [not_nonempty_iff] at hne; funext x; exact hne.elim x

/-- Multiplicative discount factor `∏ k ∈ range m, (1 + lam * dist (γ k) (γ (k + 1)))`. -/
noncomputable def discountProd (lam : ℝ) (γ : ℕ → X) (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.range m, (1 + lam * dist (γ k) (γ (k + 1)))
theorem discountProd_def (lam : ℝ) (γ : ℕ → X) (m : ℕ) :
    discountProd lam γ m = ∏ k ∈ Finset.range m, (1 + lam * dist (γ k) (γ (k + 1))) := by rfl
@[simp] theorem discountProd_zero (lam : ℝ) (γ : ℕ → X) : discountProd lam γ 0 = 1 := by
  simp [discountProd_def]
theorem discountProd_succ (lam : ℝ) (γ : ℕ → X) (m : ℕ) :
    discountProd lam γ (m + 1) = discountProd lam γ m * (1 + lam * dist (γ m) (γ (m + 1))) := by
  rw [discountProd_def, Finset.prod_range_succ, ← discountProd_def]
@[simp] theorem discountProd_zero_lam (γ : ℕ → X) (m : ℕ) : discountProd 0 γ m = 1 := by
  simp [discountProd_def]
theorem one_le_discountProd {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℕ → X) (m : ℕ) :
    1 ≤ discountProd lam γ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [discountProd_succ]; nlinarith [mul_nonneg hlam (dist_nonneg (x := γ m) (y := γ (m + 1)))]
theorem discountProd_pos {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℕ → X) (m : ℕ) :
    0 < discountProd lam γ m := zero_lt_one.trans_le (one_le_discountProd hlam γ m)
theorem discountProd_add (lam : ℝ) (γ : ℕ → X) (m r : ℕ) :
    discountProd lam γ (m + r) = discountProd lam γ m * discountProd lam (fun k ↦ γ (m + k)) r := by
  rw [discountProd_def, Finset.prod_range_add, ← discountProd_def]
  exact congrArg (discountProd lam γ m * ·) (Finset.prod_congr rfl fun k _ ↦ by rw [Nat.add_assoc])

/-- Triangle-inequality lower bound `1 + lam * dist (γ 0) (γ m) ≤ discountProd lam γ m`. -/
theorem one_add_mul_dist_le_discountProd {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℕ → X) (m : ℕ) :
    1 + lam * dist (γ 0) (γ m) ≤ discountProd lam γ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [discountProd_succ]; have htri := dist_triangle (γ 0) (γ m) (γ (m + 1))
    have ha : 0 ≤ lam * dist (γ 0) (γ m) := mul_nonneg hlam dist_nonneg
    have hb : 0 ≤ lam * dist (γ m) (γ (m + 1)) := mul_nonneg hlam dist_nonneg
    calc 1 + lam * dist (γ 0) (γ (m + 1))
        ≤ 1 + lam * (dist (γ 0) (γ m) + dist (γ m) (γ (m + 1))) := by gcongr
      _ ≤ (1 + lam * dist (γ 0) (γ m)) * (1 + lam * dist (γ m) (γ (m + 1))) := by nlinarith
      _ ≤ discountProd lam γ m * (1 + lam * dist (γ m) (γ (m + 1))) :=
          mul_le_mul_of_nonneg_right ih (by positivity)

/-- Telescopic identity for discounted step lengths along a discrete trajectory `γ : ℕ → X`. -/
theorem discountProd_tele_sum {lam : ℝ} (hlam : 0 ≤ lam) (γ : ℕ → X) (m : ℕ) :
    lam * (∑ j ∈ Finset.range m, dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1)) =
      1 - (discountProd lam γ m)⁻¹ := by
  rw [Finset.mul_sum]; induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hp_m : discountProd lam γ m ≠ 0 := (discountProd_pos hlam γ m).ne'
    have hp_m1 : discountProd lam γ (m + 1) ≠ 0 := (discountProd_pos hlam γ (m + 1)).ne'
    have hstep : lam * (dist (γ m) (γ (m + 1)) / discountProd lam γ (m + 1)) =
        (discountProd lam γ m)⁻¹ - (discountProd lam γ (m + 1))⁻¹ := by
      have hrec := discountProd_succ lam γ m; field_simp [hp_m, hp_m1]; linarith
    linarith

/-- Multi-step discounted control cost in `ℝ≥0∞` along `γ : ℕ → X` of horizon `n`. -/
noncomputable def laxStepCostENN (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (n : ℕ) (γ : ℕ → X) : ℝ≥0∞ :=
  u (γ n) / ENNReal.ofReal (discountProd lam γ n) + ∑ j ∈ Finset.range n,
    ENNReal.ofReal (ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1))
theorem laxStepCostENN_def (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) (n : ℕ) (γ : ℕ → X) :
    laxStepCostENN lam ℓ u n γ = u (γ n) / ENNReal.ofReal (discountProd lam γ n) +
      ∑ j ∈ Finset.range n,
        ENNReal.ofReal (ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1)) := by rfl

/-- Multi-step discounted control cost in `ℝ` along `γ : ℕ → X` of horizon `n`. -/
noncomputable def laxStepCost (lam : ℝ) (ℓ u : X → ℝ) (n : ℕ) (γ : ℕ → X) : ℝ :=
  u (γ n) / discountProd lam γ n +
    ∑ j ∈ Finset.range n, ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1)
theorem laxStepCost_def (lam : ℝ) (ℓ u : X → ℝ) (n : ℕ) (γ : ℕ → X) :
    laxStepCost lam ℓ u n γ = u (γ n) / discountProd lam γ n +
      ∑ j ∈ Finset.range n, ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1) := by rfl
private lemma laxStepCost_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (n : ℕ) (γ : ℕ → X) : 0 ≤ laxStepCost lam ℓ u n γ :=
  add_nonneg (div_nonneg (hu _) (discountProd_pos hlam γ n).le)
    (Finset.sum_nonneg fun j _ ↦
      div_nonneg (mul_nonneg (hℓ _) dist_nonneg) (discountProd_pos hlam γ (j + 1)).le)
theorem ofReal_laxStepCost {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (n : ℕ) (γ : ℕ → X) :
    ENNReal.ofReal (laxStepCost lam ℓ u n γ) =
      laxStepCostENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) n γ := by
  have h1 : 0 ≤ u (γ n) / discountProd lam γ n := div_nonneg (hu _) (discountProd_pos hlam γ n).le
  have h2 (j : ℕ) : 0 ≤ ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1) :=
    div_nonneg (mul_nonneg (hℓ _) dist_nonneg) (discountProd_pos hlam γ (j + 1)).le
  rw [laxStepCost_def, laxStepCostENN_def,
    ENNReal.ofReal_add h1 (Finset.sum_nonneg fun j _ ↦ h2 j),
    ENNReal.ofReal_div_of_pos (discountProd_pos hlam γ n),
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ h2 j)]

/-- Horizon-splitting identity for `laxStepCostENN` at any intermediate time `m ≤ n`. -/
theorem laxStepCostENN_split {lam : ℝ} (hlam : 0 ≤ lam) (ℓ : X → ℝ)
    (u : X → ℝ≥0∞) (γ : ℕ → X) {m n : ℕ} (hmn : m ≤ n) :
    laxStepCostENN lam ℓ u n γ =
      (∑ j ∈ Finset.range m,
        ENNReal.ofReal (ℓ (γ j) * dist (γ j) (γ (j + 1)) / discountProd lam γ (j + 1))) +
        laxStepCostENN lam ℓ u (n - m) (fun k ↦ γ (m + k)) /
          ENNReal.ofReal (discountProd lam γ m) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn; simp only [Nat.add_sub_cancel_left]
  let γ' : ℕ → X := fun k ↦ γ (m + k)
  have hDm_pos : 0 < discountProd lam γ m := discountProd_pos hlam γ m
  have hDm0 : ENNReal.ofReal (discountProd lam γ m) ≠ 0 := (ENNReal.ofReal_pos.2 hDm_pos).ne'
  rw [laxStepCostENN_def, Finset.sum_range_add, laxStepCostENN_def, ENNReal.add_div,
    div_eq_mul_inv (a := ∑ j ∈ Finset.range r, _), Finset.sum_mul]
  have hterm1 : u (γ (m + r)) / ENNReal.ofReal (discountProd lam γ (m + r)) =
      (u (γ' r) / ENNReal.ofReal (discountProd lam γ' r)) /
        ENNReal.ofReal (discountProd lam γ m) := by
    rw [discountProd_add lam γ m r, ENNReal.ofReal_mul hDm_pos.le,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hDm0) (Or.inl ENNReal.ofReal_ne_top)]
    change u (γ' r) * (_ * _) = _; ac_rfl
  have hterm2 : (∑ i ∈ Finset.range r, ENNReal.ofReal
      (ℓ (γ (m + i)) * dist (γ (m + i)) (γ (m + i + 1)) / discountProd lam γ (m + i + 1))) =
      ∑ i ∈ Finset.range r,
        ENNReal.ofReal (ℓ (γ' i) * dist (γ' i) (γ' (i + 1)) / discountProd lam γ' (i + 1)) *
          (ENNReal.ofReal (discountProd lam γ m))⁻¹ := Finset.sum_congr rfl fun i _ ↦ by
    rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hDm_pos, div_div,
      mul_comm (discountProd lam γ' (i + 1)), ← discountProd_add lam γ m (i + 1)]
    dsimp only [γ']; rw [Nat.add_assoc]
  rw [hterm1, hterm2]; ac_rfl

/-- Multi-step discrete control representation of `(laxOleinikENN lam ℓ)^[n] u x` in `ℝ≥0∞`. -/
theorem iterate_laxOleinikENN_eq_iInf {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (u : X → ℝ≥0∞) (n : ℕ) (x : X) :
    (laxOleinikENN lam ℓ)^[n] u x = ⨅ γ : {γ : ℕ → X // γ 0 = x}, laxStepCostENN lam ℓ u n γ.1 := by
  induction n generalizing x with
  | zero =>
    have : Nonempty {γ : ℕ → X // γ 0 = x} := ⟨⟨fun _ ↦ x, rfl⟩⟩
    have h0 (γ : {γ : ℕ → X // γ 0 = x}) : laxStepCostENN lam ℓ u 0 γ.1 = u x := by
      simp [laxStepCostENN_def, γ.2]
    simp [h0]
  | succ n ih =>
    rw [Function.iterate_succ_apply', laxOleinikENN_def]
    have hstep (y : X) : ((laxOleinikENN lam ℓ)^[n] u y + ENNReal.ofReal (ℓ x) * edist x y) /
        (1 + ENNReal.ofReal lam * edist x y) = ⨅ η : {η : ℕ → X // η 0 = y},
          laxStepCostENN lam ℓ u (n + 1) (fun k ↦ Nat.casesOn k x η.1) := by
      have hD_real : 0 < 1 + lam * dist x y := by positivity
      have hD_eq : (1 + ENNReal.ofReal lam * edist x y : ℝ≥0∞) =
          ENNReal.ofReal (1 + lam * dist x y) := by
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hlam dist_nonneg), ENNReal.ofReal_one,
          edist_dist, ENNReal.ofReal_mul hlam]
      have hc_eq : ENNReal.ofReal (ℓ x) * edist x y = ENNReal.ofReal (ℓ x * dist x y) := by
        rw [edist_dist, ENNReal.ofReal_mul (hℓ x)]
      rw [ih y, hD_eq, hc_eq, iInf_add_div_ennreal _ _ (ENNReal.ofReal_pos.2 hD_real).ne'
        ENNReal.ofReal_ne_top]; refine iInf_congr fun η ↦ ?_
      let γ : ℕ → X := fun k ↦ Nat.casesOn k x η.1
      have hsplit := laxStepCostENN_split hlam ℓ u γ (Nat.succ_le_succ (Nat.zero_le n))
      simp only [Nat.succ_sub_one, Finset.sum_range_one, Nat.zero_add] at hsplit
      have hγ0 : γ 0 = x := rfl; have hγ1 : γ 1 = y := η.2
      have hγ_shift : (fun k ↦ γ (1 + k)) = η.1 := funext fun k ↦ by rw [Nat.add_comm 1 k]
      have hD1 : discountProd lam γ 1 = 1 + lam * dist x y := by
        rw [discountProd_succ, discountProd_zero, one_mul, Nat.zero_add, hγ0, hγ1]
      rw [hsplit, hγ0, hγ1, hγ_shift, hD1, ENNReal.ofReal_div_of_pos hD_real,
        ENNReal.add_div, add_comm]
    simp only [hstep]
    refine le_antisymm ?_ (le_iInf fun y ↦ le_iInf fun η ↦
      iInf_le (fun γ : {γ : ℕ → X // γ 0 = x} ↦ laxStepCostENN lam ℓ u (n + 1) γ.1)
        ⟨fun k ↦ Nat.casesOn k x η.1, rfl⟩)
    refine le_iInf fun γ ↦ ?_; let η : {η : ℕ → X // η 0 = γ.1 1} := ⟨fun k ↦ γ.1 (k + 1), rfl⟩
    have heq : (fun k ↦ Nat.casesOn k x η.1) = γ.1 := funext fun k ↦ by
      cases k with | zero => exact γ.2.symm | succ k => rfl
    exact (iInf_le _ (γ.1 1)).trans ((iInf_le _ η).trans_eq (by rw [heq]))

/-- Finite-horizon trajectory representation of `(laxOleinikENN lam ℓ)^[n] u x`. -/
theorem iterate_laxOleinikENN_eq_iInf_fin {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (u : X → ℝ≥0∞) (n : ℕ) (x : X) :
    (laxOleinikENN lam ℓ)^[n] u x = ⨅ γ : {γ : Fin (n + 1) → X // γ 0 = x},
      laxStepCostENN lam ℓ u n (fun k ↦ if hk : k < n + 1 then γ.1 ⟨k, hk⟩ else x) := by
  rw [iterate_laxOleinikENN_eq_iInf hlam hℓ u n x]
  have hcost_congr {γ₁ γ₂ : ℕ → X} (h : ∀ k ≤ n, γ₁ k = γ₂ k) :
      laxStepCostENN lam ℓ u n γ₁ = laxStepCostENN lam ℓ u n γ₂ := by
    have hprod : ∀ m ≤ n, discountProd lam γ₁ m = discountProd lam γ₂ m := fun m hm ↦ by
      rw [discountProd_def, discountProd_def]; refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_range.1 hk; rw [h k (by omega), h (k + 1) (by omega)]
    rw [laxStepCostENN_def, laxStepCostENN_def, h n le_rfl, hprod n le_rfl]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [h j (by omega), h (j + 1) (by omega), hprod (j + 1) (by omega)]
  refine le_antisymm (le_iInf fun γ ↦ iInf_le
      (fun η : {η : ℕ → X // η 0 = x} ↦ laxStepCostENN lam ℓ u n η.1)
      ⟨fun k ↦ if hk : k < n + 1 then γ.1 ⟨k, hk⟩ else x, by simp [γ.2]⟩)
    (le_iInf fun η ↦ (iInf_le _ (⟨fun i ↦ η.1 i.1, η.2⟩ :
      {γ : Fin (n + 1) → X // γ 0 = x})).trans_eq
      (hcost_congr fun k hk ↦ by simp [Nat.lt_succ_of_le hk]))

/-- Multi-step discrete control representation of `(laxOleinik lam ℓ)^[n] u x` for `0 ≤ u`. -/
theorem iterate_laxOleinik_eq_iInf {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (n : ℕ) (x : X) :
    (laxOleinik lam ℓ)^[n] u x = ⨅ γ : {γ : ℕ → X // γ 0 = x}, laxStepCost lam ℓ u n γ.1 := by
  have : Nonempty {γ : ℕ → X // γ 0 = x} := ⟨⟨fun _ ↦ x, rfl⟩⟩
  have hbdd : BddBelow (range fun γ : {γ : ℕ → X // γ 0 = x} ↦ laxStepCost lam ℓ u n γ.1) :=
    ⟨0, by rintro _ ⟨γ, rfl⟩; exact laxStepCost_nonneg hlam hℓ hu n γ.1⟩
  have heq := iterate_laxOleinikENN_eq_iInf hlam hℓ (fun y ↦ ENNReal.ofReal (u y)) n x
  rw [← ofReal_iterate_laxOleinik hlam hℓ hu n x] at heq
  simp only [← ofReal_laxStepCost hlam hℓ hu n] at heq
  refine le_antisymm (le_ciInf fun γ ↦ (ENNReal.ofReal_le_ofReal_iff
    (laxStepCost_nonneg hlam hℓ hu n γ.1)).1 (heq ▸ iInf_le _ γ)) ?_
  refine (ENNReal.ofReal_le_ofReal_iff (iterate_laxOleinik_nonneg hlam hℓ hu n x)).1 ?_
  rw [heq]; exact le_iInf fun γ ↦ ENNReal.ofReal_le_ofReal (ciInf_le hbdd γ)
theorem laxOleinikInfty_le_laxStepCost {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : ∀ x, 0 ≤ u x) (n : ℕ) {γ : ℕ → X} {x : X} (hγ0 : γ 0 = x) :
    laxOleinikInfty lam ℓ u x ≤ laxStepCost lam ℓ u n γ := by
  have h1 : laxOleinikInftyENN lam ℓ (fun y ↦ ENNReal.ofReal (u y)) x ≤
      ENNReal.ofReal (laxStepCost lam ℓ u n γ) := by
    rw [ofReal_laxStepCost hlam hℓ hu n γ]
    refine (laxOleinikInftyENN_le_iterate lam ℓ _ n x).trans ?_
    rw [iterate_laxOleinikENN_eq_iInf hlam hℓ _ n x]
    exact iInf_le (fun η : {η : ℕ → X // η 0 = x} ↦ laxStepCostENN lam ℓ _ n η.1) ⟨γ, hγ0⟩
  exact (ENNReal.ofReal_le_ofReal_iff (laxStepCost_nonneg hlam hℓ hu n γ)).1
    ((ofReal_laxOleinikInfty lam ℓ u x).trans_le h1)
end FixedPointAndControlFormula

end Papers.arxiv_2410_00530
