module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "Discrete Zak Transform and
   Multi-window Gabor Systems on Discrete Periodic Sets", arXiv:2409.03423,
   https://arxiv.org/abs/2409.03423. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import Papers.arxiv_2409_03423.CompletenessCharacterization
public import Papers.arxiv_2409_03423.GaborZak
public import Papers.arxiv_2409_03423.MatrixRankHelpers
public import Papers.arxiv_2409_03423.PeriodCounting

/-!
# Riesz Basis Characterization for Multi-window Gabor Systems (Proposition 1, Part 2)

Formalization of the second part of Proposition 1 (`khachiaa.tex` Proposition 1 /
`\label{KRK}`): if a multi-window Gabor system `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)`, then it is
a Riesz basis for `ℓ²(𝕊)` if and only if `card(𝕊_N) = L * M`.

The proof connects the synthesis operator `T_g^* : ℓ²(Fin M × ℤ × Fin L) →L[ℂ] ℓ²(𝕊)` to the
Zak-domain matrix `Z_g(j, θ)` via the discrete Fourier transform along `Fin M` and the
`L²([0, 1))` Fourier basis along `qℤ`, showing that `T_g^*` is injective if and only if
`rank(Z_g(j, θ)) = q * L` (i.e., `card(𝒦_j) = q * L`) for all `j ∈ Fin (M / q)`.
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace ComplexConjugate Matrix lp

namespace Papers.arxiv_2409_03423

/-! ### Auxiliary `unitExp` and unit-disk clamping helpers -/

private theorem unitExp_nsmul (x : ℝ) (n : ℕ) :
    unitExp x ^ n = unitExp ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, unitExp_add, mul_comm]

private theorem unitExp_eq_one_iff_exists_int (x : ℝ) :
    unitExp x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [unitExp_def, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
            2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) := rfl
        _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
    have hcx : (x : ℂ) = (k : ℂ) :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 hpi) hI) hmul
    exact Complex.ofReal_injective hcx
  · rw [hk, Complex.ofReal_intCast]
    ring

private def clampUnitDisk (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else ((‖z‖⁻¹ : ℝ) : ℂ) * z

private theorem norm_clampUnitDisk_le_one (z : ℂ) : ‖clampUnitDisk z‖ ≤ 1 := by
  unfold clampUnitDisk
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖z‖ := zero_lt_one.trans h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']

private theorem continuous_clampUnitDisk : Continuous clampUnitDisk := by
  have h1 : Continuous fun z : ℂ ↦ (max (1 : ℝ) ‖z‖)⁻¹ :=
    (continuous_const.max continuous_norm).inv₀ fun z ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne'
  have heq : clampUnitDisk = fun z : ℂ ↦ (((max (1 : ℝ) ‖z‖)⁻¹ : ℝ) : ℂ) * z := by
    funext z
    unfold clampUnitDisk
    split_ifs with h
    · rw [max_eq_left h, inv_one, Complex.ofReal_one, one_mul]
    · push Not at h
      rw [max_eq_right h.le]
  rw [heq]
  exact (Complex.continuous_ofReal.comp h1).mul continuous_id

/-! ### Zak–Fourier representation of the Gabor synthesis operator -/

/-- Fourier-slice representation `Φ_a(l, r, j) ∈ L²(𝕋)` of a synthesis coefficient sequence
`a ∈ ℓ²(Fin M × ℤ × Fin L)`, defined by
`n' ↦ ∑_{m ∈ Fin M} e^{2π i m j / M} a(m, r + n' q, l)`. -/
private def synthesisCircleLp {L : ℕ} (M q : ℕ) (hq : 0 < q)
    (a : lp (fun _ : Fin M × ℤ × Fin L ↦ ℂ) 2) (l : Fin L) (r : Fin q) (j : Fin M) :
    Lp ℂ 2 unitCircleHaar :=
  let h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum_all : Summable (fun idx : Fin M × ℤ × Fin L ↦ ‖a idx‖ ^ 2) := by
    have hs := (lp.memℓp a).summable (by rw [h2]; positivity)
    rw [h2] at hs
    simpa [Real.rpow_two] using hs
  let sliceLp : Fin M → lp (fun _ : ℤ ↦ ℂ) 2 := fun m ↦
    ⟨fun n' : ℤ ↦
        unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
          a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩, by
      refine memℓp_gen ?_
      rw [h2]
      have hinj : Function.Injective (fun n' : ℤ ↦ (⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ :
          Fin M × ℤ × Fin L)) := by
        intro n₁ n₂ h
        have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
        have h2' := congrArg (fun x : Fin M × ℤ × Fin L ↦ x.2.1) h
        dsimp only at h2'
        exact mul_right_cancel₀ hq0 (by linarith)
      have hterm : ∀ n' : ℤ,
          ‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
              a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ (2 : ℝ) =
            ‖a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 := by
        intro n'
        rw [norm_mul, norm_unitExp, one_mul, Real.rpow_two]
      simp_rw [hterm]
      exact hsum_all.comp_injective hinj⟩
  circleFourierBasis.repr.symm (∑ m : Fin M, sliceLp m)

private theorem circleFourierBasis_repr_synthesisCircleLp {L : ℕ} (M q : ℕ) (hq : 0 < q)
    (a : lp (fun _ : Fin M × ℤ × Fin L ↦ ℂ) 2) (l : Fin L) (r : Fin q)
    (j : Fin M) (n' : ℤ) :
    (circleFourierBasis.repr (synthesisCircleLp M q hq a l r j) : ℤ → ℂ) n' =
      ∑ m : Fin M, unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
        a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ := by
  dsimp only [synthesisCircleLp]
  rw [LinearIsometryEquiv.apply_symm_apply]
  suffices hsum : ∀ (s : Finset (Fin M)) (f : Fin M → lp (fun _ : ℤ ↦ ℂ) 2),
      ((∑ m ∈ s, f m : lp (fun _ : ℤ ↦ ℂ) 2) : ℤ → ℂ) n' = ∑ m ∈ s, (f m : ℤ → ℂ) n' by
    exact hsum Finset.univ _
  intro s f
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm, Finset.sum_insert hm, lp.coeFn_add, Pi.add_apply, ih]

private theorem eq_zero_of_synthesisCircleLp_eq_zero {L : ℕ} (M q : ℕ) (hM : 0 < M) (hq : 0 < q)
    (a : lp (fun _ : Fin M × ℤ × Fin L ↦ ℂ) 2)
    (h0 : ∀ (l : Fin L) (r : Fin q) (j : Fin M), synthesisCircleLp M q hq a l r j = 0) :
    a = 0 := by
  ext ⟨m₀, n, l⟩
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  let r : Fin q := ⟨Int.natMod n q, Int.natMod_lt (Nat.ne_of_gt hq)⟩
  let n' : ℤ := n / (q : ℤ)
  have hn_eq : (r : ℤ) + n' * (q : ℤ) = n := by
    have hnat : ((Int.natMod n q : ℕ) : ℤ) = n % (q : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg n hq0)
    dsimp only [r, n']
    rw [hnat, mul_comm]
    exact Int.emod_add_mul_ediv n (q : ℤ)
  have horth : ∀ j : Fin M,
      ∑ m : Fin M, a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ *
        unitExp (((j : ℤ) : ℝ) * ((m : ℤ) : ℝ) / (M : ℝ)) = 0 := by
    intro j
    have hj0 := congrArg (fun ψ : Lp ℂ 2 unitCircleHaar ↦
      (circleFourierBasis.repr ψ : ℤ → ℂ) n') (h0 l r j)
    rw [circleFourierBasis_repr_synthesisCircleLp, map_zero, lp.coeFn_zero, Pi.zero_apply] at hj0
    refine Eq.trans ?_ hj0
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm]
    congr 2
    ring
  have hsq := sum_fin_unitExp_inner_sq_eq hM
    (fun m : Fin M ↦ a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩)
  simp only [horth, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsq
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum0 : ∑ m : Fin M, ‖a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hsq.symm).resolve_left hMpos.ne'
  have hm0 : ‖a ⟨m₀, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 = 0 :=
    le_antisymm
      (hsum0 ▸ Finset.single_le_sum
        (f := fun m : Fin M ↦ ‖a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m₀))
      (sq_nonneg _)
  have ha0 : a ⟨m₀, (r : ℤ) + n' * (q : ℤ), l⟩ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hm0)
  rw [← hn_eq]
  exact ha0

/-- Synthesis inner-product formula in the Zak domain for `f ∈ ℓ²(𝕊)` with bounded Zak slices:
`⟪∑ c_{m,n,l} g_{m,n,l}, f⟫ =
∑_{j ∈ Fin M} ∫_0^1 ∑_{l,r} conj(Φ_a(l, r, j)(θ)) * conj((Z_{g_l}(j, θ) F(j, θ))_r) dθ`. -/
private theorem inner_synthesisCLM_eq_zak {L M N p q : ℕ} (hM : 0 < M) (hp : 0 < p) (hq : 0 < q)
    (hratio : N * q = p * M) {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S)
    {B : ℝ} (hb : InnerProductSpace.IsBesselFamily ℂ (gaborSystem g M N hS) B)
    (a : lp (fun _ : Fin M × ℤ × Fin L ↦ ℂ) 2) (f : l2Subspace S)
    (hf_bdd : isBoundedZak M p hM hp (f : lp (fun _ : ℤ ↦ ℂ) 2)) :
    ⟪hb.synthesisCLM a, f⟫_ℂ =
      ∑ j : Fin M, ∫ θ in Set.Ico (0 : ℝ) 1,
        ∑ l : Fin L, ∑ r : Fin q,
          star ((synthesisCircleLp M q hq a l r j : UnitCircle → ℂ) (θ : UnitCircle)) *
            star ((zakMatrixF M N p q hM hp (g l : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) θ).mulVec
              (zakColVec M p hM hp (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) θ) r) := by
  have hpM_pos : 0 < p * M := Nat.mul_pos hp hM
  have hhas := HasSum.map ((innerSL ℂ f).hasSum (hb.hasSum_synthesisCLM a))
    (starRingEnd ℂ) (by fun_prop)
  simp only [Function.comp_def, innerSL_apply_apply, inner_conj_symm, inner_smul_left] at hhas
  have htsum_eq : ⟪hb.synthesisCLM a, f⟫_ℂ =
      ∑' idx : Fin M × ℤ × Fin L, star (a idx) * ⟪gaborSystem g M N hS idx, f⟫_ℂ :=
    hhas.tsum_eq.symm
  rw [htsum_eq]
  have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  let e_idx : Fin M × ℤ × Fin L ≃ (Fin L × Fin q × Fin M) × ℤ :=
    { toFun := fun ⟨m, n, l⟩ ↦
        ⟨⟨l, ⟨Int.natMod n q, Int.natMod_lt (Nat.ne_of_gt hq)⟩, m⟩, n / (q : ℤ)⟩
      invFun := fun ⟨⟨l, r, m⟩, n'⟩ ↦ ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩
      left_inv := fun ⟨m, n, l⟩ ↦ by
        ext
        · rfl
        · dsimp only
          have hnat : ((Int.natMod n q : ℕ) : ℤ) = n % (q : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg n hq0)
          rw [hnat, mul_comm]
          exact Int.emod_add_mul_ediv n (q : ℤ)
        · rfl
      right_inv := fun ⟨⟨l, r, m⟩, n'⟩ ↦ by
        ext
        · rfl
        · dsimp only
          have hmod : ((r : ℤ) + n' * (q : ℤ)) % (q : ℤ) = (r : ℤ) := by
            rw [Int.add_mul_emod_self_right]
            exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt)
          dsimp only [Int.natMod]; rw [hmod]; exact Int.toNat_natCast r.1
        · rfl
        · dsimp only
          rw [Int.add_mul_ediv_right _ _ hq0,
            Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt), zero_add] }
  rw [← e_idx.symm.tsum_eq (fun idx : Fin M × ℤ × Fin L ↦
    star (a idx) * ⟪gaborSystem g M N hS idx, f⟫_ℂ)]
  have hsumm : Summable fun p_idx : (Fin L × Fin q × Fin M) × ℤ ↦
      star (a (e_idx.symm p_idx)) * ⟪gaborSystem g M N hS (e_idx.symm p_idx), f⟫_ℂ :=
    e_idx.symm.summable_iff.mpr hhas.summable
  rw [hsumm.tsum_prod, tsum_fintype]
  obtain ⟨Cf, hCf_nn, hCf_bdd⟩ := hf_bdd
  let M_fun : Fin L → Fin q → Fin M → ℝ → ℂ := fun l r j θ ↦
    star ((zakMatrixF M N p q hM hp (g l : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) θ).mulVec
      (zakColVec M p hM hp (f : lp (fun _ : ℤ ↦ ℂ) 2) (j : ℤ) θ) r)
  have hM_meas : ∀ l r j, Measurable (M_fun l r j) := by
    intro l r j
    dsimp only [M_fun, Matrix.mulVec, dotProduct, zakMatrixF_apply, zakColVec_apply]
    refine continuous_star.measurable.comp (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
    exact (measurable_zakFun (p * M) hpM_pos _ _).mul
      (continuous_star.measurable.comp (measurable_zakFun (p * M) hpM_pos _ _))
  have hM_L2 : ∀ l r j,
      MemLp (M_fun l r j) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    intro l r j
    have hsum : MemLp (fun θ : ℝ ↦
        ∑ k : Fin p,
          zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k *
            zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k) 2
        ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
      have hg_L2 : MemLp (fun θ : ℝ ↦
          zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k) 2
          ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
        refine (memLp_lift_circleLp
          (zakSlice (p * M) hpM_pos (g l : lp _ 2)
            ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ)))).ae_eq ?_
        filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g l : lp _ 2)
          ((j : ℤ) + (k : ℤ) * (M : ℤ) - (r : ℤ) * (N : ℤ))] with θ hθ
        simp [zakMatrixF_apply, hθ]
      have hf_k_meas : AEStronglyMeasurable (fun θ : ℝ ↦
          zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k)
          ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
        (continuous_star.measurable.comp
          (measurable_zakFun (p * M) hpM_pos _ _)).aestronglyMeasurable
      have hf_k_bdd : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          ‖zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k‖ ≤ Cf := by
        filter_upwards [hCf_bdd ⟨(j : ℕ) + (k : ℕ) * M, by
          have hj := j.isLt
          have hk : (k : ℕ) + 1 ≤ p := k.isLt
          have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
          linarith⟩] with θ hθ
        simpa [zakColVec_apply] using hθ
      have hlt : eLpNorm (fun θ : ℝ ↦
              zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k *
                zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k) 2
              ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) < ⊤ := by
        calc eLpNorm (fun θ : ℝ ↦
                zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k *
                  zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k) 2
                ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
            ≤ eLpNorm (fun θ : ℝ ↦
                Cf * ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k‖) 2
                ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
              have hmono : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
                  ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k *
                    zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k‖ ≤
                  ‖Cf * ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k‖‖ := by
                filter_upwards [hf_k_bdd] with θ hθ
                rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hCf_nn (norm_nonneg _)), mul_comm Cf]
                exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)
              exact eLpNorm_mono_ae (hg_L2.aestronglyMeasurable.mul hf_k_meas) hmono
          _ ≤ ENNReal.ofReal Cf *
                eLpNorm (fun θ : ℝ ↦ zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k) 2
                  ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
              have hconst : eLpNorm (fun θ : ℝ ↦
                  Cf * ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k‖) 2
                  ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
                  ENNReal.ofReal Cf *
                    eLpNorm (fun θ : ℝ ↦ ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k‖) 2
                      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
                change eLpNorm
                  (Cf • fun θ : ℝ ↦ ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k‖) 2
                  ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) = _
                rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hCf_nn]
              have hnorm_id : eLpNorm (fun θ : ℝ ↦
                  ‖zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k‖) 2
                  ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
                  eLpNorm (fun θ : ℝ ↦ zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k) 2
                    ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
                eLpNorm_congr_norm_ae hg_L2.aestronglyMeasurable.norm
                  hg_L2.aestronglyMeasurable (ae_of_all _ fun _ ↦ norm_norm _)
              rw [hconst, hnorm_id]
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_L2.eLpNorm_lt_top
      exact hlt
    have hnorm_eq : eLpNorm (M_fun l r j) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
        eLpNorm (fun θ : ℝ ↦ ∑ k : Fin p,
          zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k *
            zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k) 2
          ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      refine eLpNorm_congr_norm_ae
        (continuous_star.comp_aestronglyMeasurable hsum.aestronglyMeasurable)
        hsum.aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
      have hval : M_fun l r j θ = star (∑ k : Fin p,
          zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ r k *
            zakColVec M p hM hp (f : lp _ 2) (j : ℤ) θ k) := by
        simp only [M_fun, Matrix.mulVec, dotProduct]
      rw [hval, norm_star]
    have hM_lt :
        eLpNorm (M_fun l r j) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) < ⊤ := by
      rw [hnorm_eq]
      exact hsum.eLpNorm_lt_top
    exact hM_lt
  let Ψ_lp : Fin L → Fin q → Fin M → Lp ℂ 2 unitCircleHaar := fun l r j ↦
    (memLp_liftIcoToCircle_of_memLp (hM_meas l r j) (hM_L2 l r j)).toLp
      (liftIcoToCircle (M_fun l r j))
  have hΨ_repr : ∀ (l : Fin L) (r : Fin q) (j : Fin M) (n' : ℤ),
      (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n' =
        ∫ θ in Set.Ico (0 : ℝ) 1,
          M_fun l r j θ * unitExp (-(n' : ℝ) * θ) := by
    intro l r j n'
    rw [circleFourierBasis_repr,
      @fourierCoeff_congr_ae 1 ⟨zero_lt_one⟩ ℂ _ _ _ _
        (MemLp.coeFn_toLp (memLp_liftIcoToCircle_of_memLp (hM_meas l r j) (hM_L2 l r j)))]
    simp only [fourierCoeff, smul_eq_mul]
    rw [integral_unitCircleHaar_eq_integral_Ico]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    rw [liftIcoToCircle_coe hθ, mul_comm]
    congr 1
    rw [fourier_coe_apply]
    simp only [unitExp_def]
    congr 1
    push_cast
    ring
  have hinner_gabor : ∀ (l : Fin L) (r : Fin q) (m : Fin M) (n' : ℤ),
      ⟪gaborSystem g M N hS (e_idx.symm ⟨⟨l, r, m⟩, n'⟩), f⟫_ℂ =
        ∑ j : Fin M,
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n' *
            unitExp (-(((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ))) := by
    intro l r m n'
    have h1 : ⟪gaborSystem g M N hS (e_idx.symm ⟨⟨l, r, m⟩, n'⟩), f⟫_ℂ =
        star ⟪(f : lp _ 2), modulateOp M (m : ℤ)
          (translateOp N ((r : ℤ) + n' * (q : ℤ)) (g l : lp _ 2))⟫_ℂ := by
      rw [← inner_conj_symm]; rfl
    rw [h1, inner_gabor_eq_zakMatrixF hM hp hratio (g l : lp _ 2) (f : lp _ 2) m r n',
      star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_mul', ← unitExp_neg, hΨ_repr]
    congr 1
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [M_fun]
    rw [map_mul, ← Complex.star_def, ← unitExp_neg]
    congr 2
    ring
  have hterm_rewrite : ∀ (l : Fin L) (r : Fin q) (m : Fin M) (n' : ℤ),
      star (a (e_idx.symm ⟨⟨l, r, m⟩, n'⟩)) *
          ⟪gaborSystem g M N hS (e_idx.symm ⟨⟨l, r, m⟩, n'⟩), f⟫_ℂ =
        ∑ j : Fin M,
          star (unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
            a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩) *
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n' := by
    intro l r m n'
    rw [hinner_gabor, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [e_idx, Equiv.coe_fn_symm_mk, star_mul', ← unitExp_neg]
    ring
  simp_rw [hterm_rewrite]
  have htsum_fin : ∀ (l : Fin L) (r : Fin q) (m : Fin M),
      (∑' n' : ℤ, ∑ j : Fin M,
        star (unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
          a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩) *
        (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n') =
      ∑ j : Fin M, ∑' n' : ℤ,
        star (unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
          a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩) *
        (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n' := by
    intro l r m
    refine Summable.tsum_finsetSum fun j _ ↦ ?_
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have ha_s : Summable (fun n' : ℤ ↦
        ‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
          a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2) := by
      have hs := (lp.memℓp a).summable (by rw [h2]; positivity)
      rw [h2] at hs
      have hinj : Function.Injective (fun n' : ℤ ↦ (⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ :
          Fin M × ℤ × Fin L)) := by
        intro n₁ n₂ h
        have h2' := congrArg (fun x : Fin M × ℤ × Fin L ↦ x.2.1) h
        dsimp only at h2'
        exact mul_right_cancel₀ hq0 (by linarith)
      have hrm : ∀ n' : ℤ,
          ‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
              a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 =
            ‖a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 := by
        intro n'; rw [norm_mul, norm_unitExp, one_mul]
      simp_rw [hrm]
      simpa [Function.comp_def, Real.rpow_two] using hs.comp_injective hinj
    have hψ_s : Summable (fun n' : ℤ ↦
        ‖(circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n'‖ ^ 2) := by
      have hs := (lp.memℓp (circleFourierBasis.repr (Ψ_lp l r j))).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simpa [Real.rpow_two] using hs
    refine (ha_s.add hψ_s).of_norm_bounded fun n' ↦ ?_
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
        a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ -
      ‖(circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n'‖)]
  simp_rw [htsum_fin]
  have hsum_reorder :
      (∑ x : Fin L × Fin q × Fin M, ∑ j : Fin M, ∑' n' : ℤ,
        star (unitExp (((x.2.2 : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
          a ⟨x.2.2, (x.2.1 : ℤ) + n' * (q : ℤ), x.1⟩) *
        (circleFourierBasis.repr (Ψ_lp x.1 x.2.1 j) : ℤ → ℂ) n') =
      ∑ j : Fin M, ∑ l : Fin L, ∑ r : Fin q, ∑' n' : ℤ,
        star ((circleFourierBasis.repr (synthesisCircleLp M q hq a l r j) : ℤ → ℂ) n') *
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have htsum_m :
        (∑ m : Fin M, ∑' n' : ℤ,
          star (unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
            a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩) *
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n') =
        ∑' n' : ℤ, ∑ m : Fin M,
          star (unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
            a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩) *
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n' := by
      refine (Summable.tsum_finsetSum fun m _ ↦ ?_).symm
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      have ha_s : Summable (fun n' : ℤ ↦
          ‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
            a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2) := by
        have hs := (lp.memℓp a).summable (by rw [h2]; positivity)
        rw [h2] at hs
        have hinj : Function.Injective (fun n' : ℤ ↦ (⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ :
            Fin M × ℤ × Fin L)) := by
          intro n₁ n₂ h
          have h2' := congrArg (fun x : Fin M × ℤ × Fin L ↦ x.2.1) h
          dsimp only at h2'
          exact mul_right_cancel₀ hq0 (by linarith)
        have hrm : ∀ n' : ℤ,
            ‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
                a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 =
              ‖a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ ^ 2 := by
          intro n'; rw [norm_mul, norm_unitExp, one_mul]
        simp_rw [hrm]
        simpa [Function.comp_def, Real.rpow_two] using hs.comp_injective hinj
      have hψ_s : Summable (fun n' : ℤ ↦
          ‖(circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n'‖ ^ 2) := by
        have hs :=
          (lp.memℓp (circleFourierBasis.repr (Ψ_lp l r j))).summable (by rw [h2]; positivity)
        rw [h2] at hs
        simpa [Real.rpow_two] using hs
      refine (ha_s.add hψ_s).of_norm_bounded fun n' ↦ ?_
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
          a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩‖ -
        ‖(circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n'‖)]
    rw [htsum_m]
    refine tsum_congr fun n' ↦ ?_
    rw [circleFourierBasis_repr_synthesisCircleLp, star_sum, Finset.sum_mul]
  rw [hsum_reorder]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hparseval : ∀ (l : Fin L) (r : Fin q),
      (∑' n' : ℤ,
        star ((circleFourierBasis.repr (synthesisCircleLp M q hq a l r j) : ℤ → ℂ) n') *
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n') =
      ∫ θ in Set.Ico (0 : ℝ) 1,
        star ((synthesisCircleLp M q hq a l r j : UnitCircle → ℂ) (θ : UnitCircle)) *
          M_fun l r j θ := by
    intro l r
    have h1 : (∑' n' : ℤ,
        star ((circleFourierBasis.repr (synthesisCircleLp M q hq a l r j) : ℤ → ℂ) n') *
          (circleFourierBasis.repr (Ψ_lp l r j) : ℤ → ℂ) n') =
        ⟪circleFourierBasis.repr (synthesisCircleLp M q hq a l r j),
          circleFourierBasis.repr (Ψ_lp l r j)⟫_ℂ := by
      rw [lp.inner_eq_tsum]
      refine tsum_congr fun n' ↦ ?_
      simp [mul_comm]
    rw [h1, circleFourierBasis.repr.inner_map_map, L2.inner_def,
      integral_unitCircleHaar_eq_integral_Ico]
    refine integral_congr_ae ?_
    have hcoe : (Ψ_lp l r j : UnitCircle → ℂ) =ᵐ[unitCircleHaar] liftIcoToCircle (M_fun l r j) :=
      MemLp.coeFn_toLp (memLp_liftIcoToCircle_of_memLp (hM_meas l r j) (hM_L2 l r j))
    have hcoe_ico : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (Ψ_lp l r j : UnitCircle → ℂ) (θ : UnitCircle) =
          liftIcoToCircle (M_fun l r j) (θ : UnitCircle) := by
      refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ hcoe
      exact measurableSet_eq_fun (Lp.stronglyMeasurable (Ψ_lp l r j)).measurable
        (measurable_liftIcoToCircle (hM_meas l r j))
    filter_upwards [hcoe_ico, ae_restrict_mem measurableSet_Ico] with θ hθ_eq hθ_mem
    simp [hθ_eq, liftIcoToCircle_coe hθ_mem, mul_comm]
  simp_rw [hparseval]
  have hint_r : ∀ l : Fin L,
      (∑ r : Fin q, ∫ θ in Set.Ico (0 : ℝ) 1,
        star ((synthesisCircleLp M q hq a l r j : UnitCircle → ℂ) (θ : UnitCircle)) *
          M_fun l r j θ) =
      ∫ θ in Set.Ico (0 : ℝ) 1, ∑ r : Fin q,
        star ((synthesisCircleLp M q hq a l r j : UnitCircle → ℂ) (θ : UnitCircle)) *
          M_fun l r j θ := by
    intro l
    rw [← integral_finsetSum]
    intro r _
    have h1 := (memLp_lift_circleLp (synthesisCircleLp M q hq a l r j)).star
    exact h1.integrable_mul (hM_L2 l r j)
  simp_rw [hint_r]
  rw [← integral_finsetSum]
  intro l _
  refine integrable_finsetSum Finset.univ fun r _ ↦ ?_
  have h1 := (memLp_lift_circleLp (synthesisCircleLp M q hq a l r j)).star
  exact h1.integrable_mul (hM_L2 l r j)

/-! ### Proposition 1 (part 2, `\label{KRK}`): Riesz basis characterization -/

/-- **Proposition 1 (part 2)** (`khachiaa.tex` Proposition 1 / `\label{KRK}`):
Assume that `𝒢(g, L, M, N)` is a frame for `ℓ²(𝕊)`. Then `𝒢(g, L, M, N)` is a Riesz basis for
`ℓ²(𝕊)` if and only if `card(𝕊_N) = LM`. -/
theorem isRieszBasis_gaborSystem_iff_card_periodSection_eq {L M N p q : ℕ} (hM : 0 < M)
    (hN : 0 < N) (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (hratio : N * q = p * M)
    {S : Set ℤ} (hS : IsPeriodicSet N S) (g : Fin L → l2Subspace S) {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (gaborSystem g M N hS) A B) :
    (∃ A' B' : ℝ, InnerProductSpace.IsRieszBasis ℂ (gaborSystem g M N hS) A' B') ↔
      (periodSection N S).card = L * M := by
  classical
  have hfin_Ico : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hpM_pos : 0 < p * M := Nat.mul_pos hp hM
  have hcomplete : InnerProductSpace.IsCompleteFamily ℂ (gaborSystem g M N hS) :=
    InnerProductSpace.isCompleteFamily_iff.mpr hf.dense_span_range
  have hK_le : ∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card ≤ q * L := by
    intro j
    have hae := ((isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mp
      hcomplete).1 j
    have hne_ae : ¬ (∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), False) := by
      rw [ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Ico]
      simp
    have hex : ∃ θ : ℝ,
        (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2)) (j : ℤ) θ).rank =
          (indexSetK S M p (j : ℤ)).card := by
      by_contra hno
      push Not at hno
      exact hne_ae (hae.mono fun θ hθ ↦ hno θ hθ)
    obtain ⟨θ, hrank⟩ := hex
    rw [← hrank]
    have hle := Matrix.rank_le_card_height
      (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2)) (j : ℤ) θ)
    simpa [Fintype.card_prod, mul_comm] using hle
  refine ⟨?_, fun hcard_eq ↦ ?_⟩
  · rintro ⟨A', B', hb⟩
    by_contra hne_card
    have hnot_all : ¬ ∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card = q * L := fun hall ↦
      hne_card ((card_periodSection_eq_iff_card_indexSetK_eq
        hM hN hp hq hcop hratio hS hK_le).mp hall)
    push Not at hnot_all
    obtain ⟨j₀, hj₀_ne⟩ := hnot_all
    have hj₀_lt : (indexSetK S M p (j₀ : ℤ)).card < q * L :=
      lt_of_le_of_ne (hK_le j₀) hj₀_ne
    have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
    let j₀_M : Fin M := ⟨(j₀ : ℕ), lt_of_lt_of_le j₀.isLt (Nat.div_le_self M q)⟩
    let ZT : ℝ → Matrix (Fin p) (Fin (L * q)) ℂ := fun θ ↦
      (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2)) (j₀ : ℤ) θ)ᵀ.submatrix
        (Equiv.refl (Fin p)) finProdFinEquiv.symm
    have hZT_meas : ∀ (k : Fin p) (c : Fin (L * q)), Measurable fun θ : ℝ ↦ ZT θ k c := by
      intro k c
      dsimp only [ZT]
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.refl_apply]
      exact measurable_zakFun (p * M) hpM_pos _ _
    obtain ⟨w, hw_meas, hw_bdd, hw_ker, hw_rank⟩ :=
      exists_measurable_bounded_ker_vec p (L * q) ZT hZT_meas
    let c_fun : ℝ → Fin L → Fin q → ℂ := fun θ l r ↦
      if θ ∈ Set.Ico (0 : ℝ) 1 then w θ (finProdFinEquiv (l, r)) else 0
    have hc_memLp : ∀ (l : Fin L) (r : Fin q),
        MemLp (liftIcoToCircle (fun θ ↦ c_fun θ l r)) 2 unitCircleHaar := by
      intro l r
      have hmeas : Measurable fun θ : ℝ ↦ c_fun θ l r := by
        dsimp only [c_fun]
        exact Measurable.ite measurableSet_Ico (hw_meas (finProdFinEquiv (l, r))) measurable_const
      refine memLp_liftIcoToCircle_of_memLp hmeas
        (MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_))
      dsimp only [c_fun]
      split_ifs
      · exact hw_bdd θ (finProdFinEquiv (l, r))
      · simp
    let c_lp : Fin L → Fin q → Lp ℂ 2 unitCircleHaar := fun l r ↦
      (hc_memLp l r).toLp (liftIcoToCircle (fun θ ↦ c_fun θ l r))
    have hc_ne_zero : ∃ (l₀ : Fin L) (r₀ : Fin q), c_lp l₀ r₀ ≠ 0 := by
      have hae_rank := ((isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mp
        hcomplete).1 j₀
      have hpos_set : 0 < ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1))
          {θ : ℝ | w θ ≠ 0} := by
        by_contra h0
        simp only [not_lt, nonpos_iff_eq_zero] at h0
        have hae_w0 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            w θ = 0 := by
          rw [ae_iff]; exact h0
        have hfalse : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), False := by
          filter_upwards [hae_rank, hae_w0] with θ hθ_rk hθ_w0
          have hZT_rk : (ZT θ).rank < L * q := by
            have h1 : (ZT θ).rank =
                (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp _ 2)) (j₀ : ℤ) θ).rank := by
              rw [Matrix.rank_submatrix, Matrix.rank_transpose]
            rw [h1, hθ_rk]; linarith
          exact hw_rank θ hZT_rk hθ_w0
        rw [ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Ico] at hfalse
        simp at hfalse
      by_contra hall0
      push Not at hall0
      have hae_all : ∀ (l : Fin L) (r : Fin q),
          ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            liftIcoToCircle (fun θ' ↦ c_fun θ' l r) (θ : UnitCircle) = 0 := by
        intro l r
        have h0 := hall0 l r
        have hae_circle : liftIcoToCircle (fun θ' ↦ c_fun θ' l r) =ᵐ[unitCircleHaar] 0 := by
          have hcoe := (hc_memLp l r).coeFn_toLp
          change (c_lp l r : UnitCircle → ℂ) =ᵐ[unitCircleHaar] _ at hcoe
          rw [h0] at hcoe
          exact hcoe.symm.trans (Lp.coeFn_zero ℂ 2 unitCircleHaar)
        exact ae_restrict_Ico_of_ae_unitCircleHaar
          (measurableSet_eq_fun (measurable_liftIcoToCircle
            (Measurable.ite measurableSet_Ico (hw_meas (finProdFinEquiv (l, r))) measurable_const))
            measurable_const) hae_circle
      have hae_w0 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          w θ = 0 := by
        rw [ae_restrict_iff' measurableSet_Ico]
        have hae_fin : ∀ᵐ (θ : ℝ) ∂(volume : Measure ℝ),
            ∀ (l : Fin L) (r : Fin q), θ ∈ Set.Ico (0 : ℝ) 1 →
              liftIcoToCircle (fun θ' ↦ c_fun θ' l r) (θ : UnitCircle) = 0 := by
          rw [ae_all_iff]; intro l; rw [ae_all_iff]; intro r
          exact (ae_restrict_iff' measurableSet_Ico).mp (hae_all l r)
        filter_upwards [hae_fin] with θ hθ hθ_ico
        ext idx
        obtain ⟨⟨l, r⟩, rfl⟩ := finProdFinEquiv.surjective idx
        have hc0 := hθ l r hθ_ico
        rw [liftIcoToCircle_coe hθ_ico] at hc0
        simp only [c_fun, hθ_ico, ↓reduceIte] at hc0
        exact hc0
      rw [ae_iff] at hae_w0
      rw [hae_w0] at hpos_set
      exact lt_irrefl 0 hpos_set
    let a_fn : Fin M × ℤ × Fin L → ℂ := fun ⟨m, n, l⟩ ↦
      let r : Fin q := ⟨Int.natMod n q, Int.natMod_lt (Nat.ne_of_gt hq)⟩
      let n' : ℤ := n / (q : ℤ)
      ((M : ℂ)⁻¹) * unitExp (-(((m : ℤ) : ℝ) * ((j₀_M : ℤ) : ℝ) / (M : ℝ))) *
        (circleFourierBasis.repr (c_lp l r) : ℤ → ℂ) n'
    have hq0 : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    have ha_memℓp : Memℓp a_fn 2 := by
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      refine memℓp_gen ?_
      rw [h2]
      simp only [Real.rpow_two]
      let e_idx : Fin M × ℤ × Fin L ≃ (Fin L × Fin q × Fin M) × ℤ :=
        { toFun := fun ⟨m, n, l⟩ ↦
            ⟨⟨l, ⟨Int.natMod n q, Int.natMod_lt (Nat.ne_of_gt hq)⟩, m⟩, n / (q : ℤ)⟩
          invFun := fun ⟨⟨l, r, m⟩, n'⟩ ↦ ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩
          left_inv := fun ⟨m, n, l⟩ ↦ by
            ext
            · rfl
            · dsimp only
              have hnat : ((Int.natMod n q : ℕ) : ℤ) = n % (q : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg n hq0)
              rw [hnat, mul_comm]
              exact Int.emod_add_mul_ediv n (q : ℤ)
            · rfl
          right_inv := fun ⟨⟨l, r, m⟩, n'⟩ ↦ by
            ext
            · rfl
            · dsimp only
              have hmod : ((r : ℤ) + n' * (q : ℤ)) % (q : ℤ) = (r : ℤ) := by
                rw [Int.add_mul_emod_self_right]
                exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt)
              dsimp only [Int.natMod]; rw [hmod]; exact Int.toNat_natCast r.1
            · rfl
            · dsimp only
              rw [Int.add_mul_ediv_right _ _ hq0,
                Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt), zero_add] }
      rw [← e_idx.symm.summable_iff (f := fun idx : Fin M × ℤ × Fin L ↦ ‖a_fn idx‖ ^ 2)]
      change Summable fun p_idx : (Fin L × Fin q × Fin M) × ℤ ↦ ‖a_fn (e_idx.symm p_idx)‖ ^ 2
      refine (summable_prod_of_nonneg
        (f := fun p_idx : (Fin L × Fin q × Fin M) × ℤ ↦ ‖a_fn (e_idx.symm p_idx)‖ ^ 2)
        (fun _ ↦ sq_nonneg _)).mpr ⟨fun ⟨l, r, m⟩ ↦ ?_, (hasSum_fintype _).summable⟩
      have hs := (lp.memℓp (circleFourierBasis.repr (c_lp l r))).summable (by rw [h2]; positivity)
      rw [h2] at hs
      simp only [Real.rpow_two] at hs
      have hterm : ∀ n' : ℤ,
          ‖a_fn (e_idx.symm ⟨⟨l, r, m⟩, n'⟩)‖ ^ 2 =
            ((M : ℝ)⁻¹) ^ 2 * ‖(circleFourierBasis.repr (c_lp l r) : ℤ → ℂ) n'‖ ^ 2 := by
        intro n'
        have hsub := e_idx.apply_symm_apply ⟨⟨l, r, m⟩, n'⟩
        have hr_eq : (⟨Int.natMod ((r : ℤ) + n' * (q : ℤ)) q,
            Int.natMod_lt (Nat.ne_of_gt hq)⟩ : Fin q) = r :=
          congrArg (fun x ↦ x.1.2.1) hsub
        have hn'_eq : ((r : ℤ) + n' * (q : ℤ)) / (q : ℤ) = n' :=
          congrArg Prod.snd hsub
        dsimp only [e_idx, Equiv.coe_fn_symm_mk, a_fn]
        rw [hr_eq, hn'_eq, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
          norm_unitExp, mul_one, mul_pow]
      simp_rw [hterm]
      exact hs.mul_left _
    let a : lp (fun _ : Fin M × ℤ × Fin L ↦ ℂ) 2 := ⟨a_fn, ha_memℓp⟩
    have ha_ne : a ≠ 0 := by
      obtain ⟨l₀, r₀, hc₀⟩ := hc_ne_zero
      have hrepr_ne : circleFourierBasis.repr (c_lp l₀ r₀) ≠ 0 := fun h ↦
        hc₀ (circleFourierBasis.repr.injective (by simp [h]))
      have hex_n' : ∃ n' : ℤ, (circleFourierBasis.repr (c_lp l₀ r₀) : ℤ → ℂ) n' ≠ 0 := by
        by_contra hall0; push Not at hall0; exact hrepr_ne (lp.ext (funext hall0))
      obtain ⟨n'₀, hn'₀⟩ := hex_n'
      intro ha0
      have hval := congrArg (fun u : lp _ 2 ↦ (u : Fin M × ℤ × Fin L → ℂ)
        ⟨⟨0, hM⟩, (r₀ : ℤ) + n'₀ * (q : ℤ), l₀⟩) ha0
      have hmod : ((r₀ : ℤ) + n'₀ * (q : ℤ)) % (q : ℤ) = (r₀ : ℤ) := by
        rw [Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r₀.isLt)
      have hnat : Int.natMod ((r₀ : ℤ) + n'₀ * (q : ℤ)) q = r₀.1 := by
        dsimp only [Int.natMod]; rw [hmod]; exact Int.toNat_natCast r₀.1
      have hdiv : ((r₀ : ℤ) + n'₀ * (q : ℤ)) / (q : ℤ) = n'₀ := by
        rw [Int.add_mul_ediv_right _ _ hq0,
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r₀.isLt), zero_add]
      have hr_eq : (⟨Int.natMod ((r₀ : ℤ) + n'₀ * (q : ℤ)) q,
          Int.natMod_lt (Nat.ne_of_gt hq)⟩ : Fin q) = r₀ := Fin.ext hnat
      dsimp only [a, a_fn] at hval
      rw [hr_eq, hdiv] at hval
      simp only [Int.ofNat_zero, Int.cast_zero, zero_mul, neg_zero, zero_div, unitExp_zero,
        mul_one] at hval
      rcases mul_eq_zero.mp hval with hinv | h_zero
      · exact absurd (inv_eq_zero.mp hinv) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM))
      · exact hn'₀ h_zero
    have hsyn_slice : ∀ (l : Fin L) (r : Fin q) (j : Fin M),
        synthesisCircleLp M q hq a l r j = if j = j₀_M then c_lp l r else 0 := by
      intro l r j
      apply circleFourierBasis.repr.injective
      ext n'
      rw [circleFourierBasis_repr_synthesisCircleLp]
      have hmod : ((r : ℤ) + n' * (q : ℤ)) % (q : ℤ) = (r : ℤ) := by
        rw [Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt)
      have hnat : Int.natMod ((r : ℤ) + n' * (q : ℤ)) q = r.1 := by
        dsimp only [Int.natMod]; rw [hmod]; exact Int.toNat_natCast r.1
      have hdiv : ((r : ℤ) + n' * (q : ℤ)) / (q : ℤ) = n' := by
        rw [Int.add_mul_ediv_right _ _ hq0,
          Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (by exact_mod_cast r.isLt), zero_add]
      have hr_eq : (⟨Int.natMod ((r : ℤ) + n' * (q : ℤ)) q,
          Int.natMod_lt (Nat.ne_of_gt hq)⟩ : Fin q) = r := Fin.ext hnat
      have hterm : ∀ m : Fin M,
          unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
              a ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ =
            ((M : ℂ)⁻¹) * (circleFourierBasis.repr (c_lp l r) : ℤ → ℂ) n' *
              (unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
                star (unitExp (((m : ℤ) : ℝ) * ((j₀_M : ℤ) : ℝ) / (M : ℝ)))) := by
        intro m
        change unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
            a_fn ⟨m, (r : ℤ) + n' * (q : ℤ), l⟩ = _
        dsimp only [a_fn]
        rw [hr_eq, hdiv, ← unitExp_neg]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have horth : ∑ m : Fin M,
          unitExp (((m : ℤ) : ℝ) * ((j : ℤ) : ℝ) / (M : ℝ)) *
            star (unitExp (((m : ℤ) : ℝ) * ((j₀_M : ℤ) : ℝ) / (M : ℝ))) =
          if j = j₀_M then (M : ℂ) else 0 := by
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
        by_cases h12 : j = j₀_M
        · subst h12
          simp only [↓reduceIte]
          have ht1 : ∀ m : Fin M,
              unitExp (((m : ℤ) : ℝ) * ((j₀_M : ℤ) : ℝ) / (M : ℝ)) *
                star (unitExp (((m : ℤ) : ℝ) * ((j₀_M : ℤ) : ℝ) / (M : ℝ))) = 1 := by
            intro m; rw [← unitExp_sub, sub_self, unitExp_zero]
          simp_rw [ht1]
          simp
        · simp only [h12, ↓reduceIte]
          let d : ℤ := (j : ℤ) - (j₀_M : ℤ)
          let ω : ℂ := unitExp ((d : ℝ) / (M : ℝ))
          have hω_ne : ω ≠ 1 := by
            intro hω1
            rw [unitExp_eq_one_iff_exists_int] at hω1
            obtain ⟨k, hk⟩ := hω1
            have hdk : (d : ℤ) = k * (M : ℤ) := by
              have : (d : ℝ) = (k : ℝ) * (M : ℝ) := (div_eq_iff hM0).mp hk
              exact_mod_cast this
            have hj₁_lt : (j : ℤ) < (M : ℤ) := Nat.cast_lt.mpr j.isLt
            have hj₂_lt : (j₀_M : ℤ) < (M : ℤ) := Nat.cast_lt.mpr j₀_M.isLt
            have hk0 : k = 0 := by
              nlinarith [Nat.cast_nonneg (α := ℤ) j, Nat.cast_nonneg (α := ℤ) j₀_M]
            have hd0 : d = 0 := by rw [hdk, hk0, zero_mul]
            exact h12 (Fin.ext (by omega))
          have hpow : ω ^ M = 1 := by
            dsimp only [ω]
            rw [unitExp_nsmul, mul_div_cancel₀ _ hM0, unitExp_int]
          have hgeom : ∑ m ∈ Finset.range M, ω ^ m = 0 := by
            have h := mul_geom_sum ω M
            rw [hpow, sub_self] at h
            exact mul_eq_zero.mp h |>.resolve_left (sub_ne_zero.mpr hω_ne)
          rw [← Fin.sum_univ_eq_sum_range] at hgeom
          refine Eq.trans ?_ hgeom
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← unitExp_sub]
          dsimp only [ω, d]
          rw [unitExp_nsmul]
          congr 1; push_cast; ring
      rw [horth]
      by_cases hjj : j = j₀_M
      · subst hjj
        have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
        simp only [↓reduceIte]
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul]
      · simp [hjj]
    have hsyn0 : hf.isBesselFamily.synthesisCLM a = 0 := by
      refine ext_inner_right ℂ fun f ↦ ?_
      rw [inner_zero_left]
      have hdense := dense_isBoundedZak_l2Subspace M p hM hp S
      have hclosed : IsClosed {u : l2Subspace S | ⟪hf.isBesselFamily.synthesisCLM a, u⟫_ℂ = 0} :=
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
      suffices hsub : {u : l2Subspace S |
          isBoundedZak M p hM hp (u : lp (fun _ : ℤ ↦ ℂ) 2)} ⊆
          {u : l2Subspace S | ⟪hf.isBesselFamily.synthesisCLM a, u⟫_ℂ = 0} by
        have hcl := closure_minimal hsub hclosed
        rw [hdense.closure_eq] at hcl
        exact hcl (Set.mem_univ f)
      intro u hu
      dsimp only [Set.mem_ofPred_eq]
      rw [inner_synthesisCLM_eq_zak hM hp hq hratio hS g hf.isBesselFamily a u hu]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hjj : j = j₀_M
      · subst hjj
        refine integral_eq_zero_of_ae ?_
        have hae_all : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
            ∀ (l : Fin L) (r : Fin q),
              (c_lp l r : UnitCircle → ℂ) (θ : UnitCircle) =
                liftIcoToCircle (fun θ' ↦ c_fun θ' l r) (θ : UnitCircle) := by
          rw [ae_all_iff]; intro l; rw [ae_all_iff]; intro r
          refine ae_restrict_Ico_of_ae_unitCircleHaar ?_ (MemLp.coeFn_toLp (hc_memLp l r))
          exact measurableSet_eq_fun (Lp.stronglyMeasurable (c_lp l r)).measurable
            (measurable_liftIcoToCircle (Measurable.ite measurableSet_Ico
              (hw_meas (finProdFinEquiv (l, r))) measurable_const))
        filter_upwards [hae_all, ae_restrict_mem measurableSet_Ico] with θ hθ_eq hθ_mem
        have hker0 : ∀ k : Fin p, (ZT θ).mulVec (w θ) k = 0 := fun k ↦ congrFun (hw_ker θ) k
        have hsum0 : ∑ k : Fin p,
            star ((ZT θ).mulVec (w θ) k) *
              star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hker0 k, star_zero, zero_mul]
        change (∑ l : Fin L, ∑ r : Fin q,
          star ((synthesisCircleLp M q hq a l r j₀_M : UnitCircle → ℂ) (θ : UnitCircle)) *
            star ((zakMatrixF M N p q hM hp (g l : lp _ 2) (j₀_M : ℤ) θ).mulVec
              (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ) r)) = 0
        rw [← hsum0]
        simp only [hsyn_slice, ↓reduceIte]
        have hrewrite :
            (∑ l : Fin L, ∑ r : Fin q,
              star ((c_lp l r : UnitCircle → ℂ) (θ : UnitCircle)) *
                star ((zakMatrixF M N p q hM hp (g l : lp _ 2) (j₀_M : ℤ) θ).mulVec
                  (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ) r)) =
            ∑ l : Fin L, ∑ r : Fin q,
              star (w θ (finProdFinEquiv (l, r))) *
                ∑ k : Fin p,
                  star (zakMatrixF M N p q hM hp (g l : lp _ 2) (j₀_M : ℤ) θ r k) *
                    star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hθ_eq l r, liftIcoToCircle_coe hθ_mem]
          simp only [c_fun, hθ_mem, ↓reduceIte, Matrix.mulVec, dotProduct, star_sum, star_mul']
        rw [hrewrite]
        simp_rw [Finset.mul_sum]
        conv_lhs => enter [2, l]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        have hswap : ∀ k : Fin p,
            (∑ l : Fin L, ∑ r : Fin q,
              star (w θ (finProdFinEquiv (l, r))) *
                (star (zakMatrixF M N p q hM hp (g l : lp _ 2) (j₀_M : ℤ) θ r k) *
                  star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k))) =
            star ((ZT θ).mulVec (w θ) k) *
              star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k) := by
          intro k
          have hprod : (∑ l : Fin L, ∑ r : Fin q,
              star (w θ (finProdFinEquiv (l, r))) *
                (star (zakMatrixF M N p q hM hp (g l : lp _ 2) (j₀_M : ℤ) θ r k) *
                  star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k))) =
            ∑ lr : Fin L × Fin q,
              star (w θ (finProdFinEquiv lr)) *
                (star (zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀_M : ℤ) θ lr.2 k) *
                  star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k)) :=
            (Fintype.sum_prod_type (fun lr : Fin L × Fin q ↦
              star (w θ (finProdFinEquiv lr)) *
                (star (zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀_M : ℤ) θ lr.2 k) *
                  star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k)))).symm
          rw [hprod]
          have hrhs : star ((ZT θ).mulVec (w θ) k) *
              star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k) =
            ∑ lr : Fin L × Fin q,
              star (w θ (finProdFinEquiv lr)) *
                (star (zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀_M : ℤ) θ lr.2 k) *
                  star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k)) := by
            have hcomp := finProdFinEquiv.sum_comp (fun idx : Fin (L * q) ↦
              star (w θ idx) *
                (star (zakMatrixF M N p q hM hp (g (finProdFinEquiv.symm idx).1 : lp _ 2)
                  (j₀ : ℤ) θ (finProdFinEquiv.symm idx).2 k) *
                  star (zakColVec M p hM hp (u : lp _ 2) (j₀_M : ℤ) θ k)))
            simp only [Equiv.symm_apply_apply] at hcomp
            rw [hcomp]
            dsimp only [ZT, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
              Matrix.transpose_apply, Equiv.refl_apply]
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun idx _ ↦ ?_
            rw [star_mul', zakMatrixG_apply]
            ring
          exact hrhs.symm
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hswap k]
      · refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_)
        have h0 : ∀ (l : Fin L) (r : Fin q),
            star ((synthesisCircleLp M q hq a l r j : UnitCircle → ℂ) (θ : UnitCircle)) = 0 := by
          intro l r
          simp [hsyn_slice, hjj]
        simp only [h0, zero_mul, Finset.sum_const_zero]
        rfl
    exact ha_ne (hf.injective_synthesisCLM_of_isMinimalFamily
      (InnerProductSpace.isRieszBasis_iff.mp hb).1.isMinimalFamily
      (hsyn0.trans (map_zero _).symm))
  · have hall_K : ∀ j : Fin (M / q), (indexSetK S M p (j : ℤ)).card = q * L :=
      (card_periodSection_eq_iff_card_indexSetK_eq hM hN hp hq hcop hratio hS hK_le).mpr hcard_eq
    have hq_dvd_M : q ∣ M := hcop.symm.dvd_of_dvd_mul_left ⟨N, by linarith⟩
    have hs_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd hM hq_dvd_M) hq
    have hs0 : ((M / q : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos)
    have hspos : (0 : ℤ) < ((M / q : ℕ) : ℤ) := Nat.cast_pos.mpr hs_pos
    have hall_K_M : ∀ j : Fin M, (indexSetK S M p (j : ℤ)).card = q * L := by
      intro j
      let j_mod : Fin (M / q) := ⟨((j : ℤ) % ((M / q : ℕ) : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos (j : ℤ) hspos
        have h2 := Int.emod_nonneg (j : ℤ) hs0
        omega⟩
      have hj_mod_eq : (j_mod : ℤ) = (j : ℤ) % ((M / q : ℕ) : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg (j : ℤ) hs0)
      have hj_decomp : (j : ℤ) =
          (j_mod : ℤ) + ((M / q : ℕ) : ℤ) * ((j : ℤ) / ((M / q : ℕ) : ℤ)) := by
        have hdiv := Int.mul_ediv_add_emod (j : ℤ) ((M / q : ℕ) : ℤ)
        linarith
      rw [hj_decomp, card_indexSetK_periodic hM hN hq hcop hratio hS]
      exact hall_K j_mod
    have hae_rank_M : ∀ j : Fin M,
        ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2)) (j : ℤ) θ).rank =
            q * L := by
      intro j
      have hae_all := ((isCompleteFamily_gaborSystem_iff hM hN hp hq hcop hratio hS g).mp
        hcomplete).2 (j : ℤ)
      have hae_ico := ae_restrict_of_ae (s := Set.Ico (0 : ℝ) 1) hae_all
      filter_upwards [hae_ico] with θ hθ
      rw [hθ, hall_K_M j]
    refine ⟨A, B, hf.isRieszBasis_of_injective_synthesisCLM ?_⟩
    rw [injective_iff_map_eq_zero]
    intro a ha0
    refine eq_zero_of_synthesisCircleLp_eq_zero M q hM hq a fun l₀ r₀ j₀ ↦ ?_
    obtain ⟨ZT_j₀, hZT_j₀_def⟩ : ∃ f : ℝ → Matrix (Fin p) (Fin (L * q)) ℂ,
        f = fun θ ↦ (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp (fun _ : ℤ ↦ ℂ) 2))
          (j₀ : ℤ) θ)ᵀ.submatrix (Equiv.refl (Fin p)) finProdFinEquiv.symm := ⟨_, rfl⟩
    obtain ⟨φ_vec, hφ_vec_def⟩ : ∃ f : ℝ → Fin (L * q) → ℂ,
        f = fun (θ : ℝ) (idx : Fin (L * q)) ↦
          let lr := finProdFinEquiv.symm idx
          (synthesisCircleLp M q hq a lr.1 lr.2 j₀ : UnitCircle → ℂ) (θ : UnitCircle) := ⟨_, rfl⟩
    obtain ⟨v_vec, hv_vec_def⟩ : ∃ f : ℝ → Fin p → ℂ,
        f = fun θ k ↦ (ZT_j₀ θ).mulVec (φ_vec θ) k := ⟨_, rfl⟩
    obtain ⟨Ψ, hΨ_def⟩ : ∃ f : Fin (p * M) → ℝ → ℂ,
        f = fun (m : Fin (p * M)) (θ : ℝ) ↦
          let jm : Fin M := ⟨(m : ℕ) % M, Nat.mod_lt _ hM⟩
          let km : Fin p := ⟨(m : ℕ) / M,
            (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [Nat.mul_comm] using m.isLt)⟩
          if jm = j₀ ∧ km ∈ indexSetK S M p (j₀ : ℤ) then
            clampUnitDisk (v_vec θ km)
          else 0 := ⟨_, rfl⟩
    have hΨm : ∀ m : Fin (p * M), Measurable (Ψ m) := by
      intro m
      rw [hΨ_def]
      dsimp only
      split_ifs
      · refine continuous_clampUnitDisk.measurable.comp ?_
        rw [hv_vec_def, hZT_j₀_def, hφ_vec_def]
        dsimp only [Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum Finset.univ fun idx _ ↦ ?_
        have hm1 : Measurable fun θ : ℝ ↦
            (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp _ 2)) (j₀ : ℤ) θ)ᵀ.submatrix
              (Equiv.refl (Fin p)) finProdFinEquiv.symm
              ⟨m.1 / M, Nat.div_lt_of_lt_mul (m.isLt.trans_eq (Nat.mul_comm p M))⟩ idx := by
          simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.refl_apply]
          exact measurable_zakFun (p * M) hpM_pos _ _
        have hm2 : Measurable fun θ : ℝ ↦
            (synthesisCircleLp M q hq a (finProdFinEquiv.symm idx).1
              (finProdFinEquiv.symm idx).2 j₀ : UnitCircle → ℂ) (θ : UnitCircle) :=
          (Lp.stronglyMeasurable _).measurable.comp AddCircle.measurable_mk'
        exact hm1.mul hm2
      · exact measurable_const
    have hΨL2 : ∀ m : Fin (p * M),
        MemLp (Ψ m) 2 ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
      intro m
      refine MemLp.of_bound (hΨm m).aestronglyMeasurable 1 (ae_of_all _ fun θ ↦ ?_)
      rw [hΨ_def]
      dsimp only
      split_ifs
      · exact norm_clampUnitDisk_le_one _
      · simp
    have hpM_eq_qN : p * M = q * N := by linarith
    have hS_pM : IsPeriodicSet (p * M) S := by
      refine ⟨hS.1, fun x hx n ↦ ?_⟩
      have hx' : x + (n * (q : ℤ)) * (N : ℤ) ∈ S := hS.add_int_mul hx (n * (q : ℤ))
      have hpM_z : ((p * M : ℕ) : ℤ) = (q : ℤ) * (N : ℤ) := by exact_mod_cast hpM_eq_qN
      convert hx' using 1
      rw [hpM_z]; ring
    have hΨS : ∀ m : Fin (p * M), m ∉ periodSection (p * M) S →
        ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)), Ψ m θ = 0 := by
      intro m hm_not
      refine ae_of_all _ fun θ ↦ ?_
      rw [hΨ_def]
      dsimp only
      split_ifs with hcond
      · exfalso
        apply hm_not
        rw [mem_periodSection_iff]
        have hm_eq : (m : ℤ) = (j₀ : ℤ) +
            (((m : ℕ) / M : ℕ) : ℤ) * (M : ℤ) := by
          have hdiv := Nat.mod_add_div (m : ℕ) M
          have hjm : (m : ℕ) % M = (j₀ : ℕ) := congrArg Fin.val hcond.1
          rw [hjm] at hdiv
          have hdiv' : (m : ℕ) = (j₀ : ℕ) + ((m : ℕ) / M) * M := by linarith
          exact_mod_cast hdiv'
        rw [hm_eq]
        exact mem_indexSetK_iff.mp hcond.2
      · rfl
    obtain ⟨u, hu_zak, _⟩ := exists_unique_l2Subspace_of_zakData hpM_pos hS_pM Ψ hΨm hΨL2 hΨS
    have hu_bdd : isBoundedZak M p hM hp (u : lp (fun _ : ℤ ↦ ℂ) 2) := by
      refine ⟨1, zero_le_one, fun m ↦ ?_⟩
      filter_upwards [hu_zak m] with θ hθ
      rw [hθ, hΨ_def]
      dsimp only
      split_ifs
      · exact norm_clampUnitDisk_le_one _
      · simp
    have hinner0 : ⟪hf.isBesselFamily.synthesisCLM a, u⟫_ℂ = 0 := by
      rw [ha0, inner_zero_left]
    rw [inner_synthesisCLM_eq_zak hM hp hq hratio hS g hf.isBesselFamily a u hu_bdd] at hinner0
    have hother_j : ∀ j : Fin M, j ≠ j₀ →
        ∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ l : Fin L, ∑ r : Fin q,
            star ((synthesisCircleLp M q hq a l r j : UnitCircle → ℂ) (θ : UnitCircle)) *
              star ((zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ).mulVec
                (zakColVec M p hM hp (u : lp _ 2) (j : ℤ) θ) r) = 0 := by
      intro j hjj
      refine integral_eq_zero_of_ae ?_
      have hae_k : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          ∀ k : Fin p, zakColVec M p hM hp (u : lp _ 2) (j : ℤ) θ k = 0 := by
        rw [ae_all_iff]; intro k
        let m_idx : Fin (p * M) := ⟨(j : ℕ) + (k : ℕ) * M, by
          have hj := j.isLt
          have hk : (k : ℕ) + 1 ≤ p := k.isLt
          have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
          linarith⟩
        filter_upwards [hu_zak m_idx] with θ hθ
        have hm_cast : ((m_idx : ℕ) : ℤ) = (j : ℤ) + (k : ℤ) * (M : ℤ) := by
          simp [m_idx]
        rw [zakColVec_apply, ← hm_cast, hθ, hΨ_def]
        dsimp only
        have hm_mod : (m_idx : ℕ) % M = (j : ℕ) := by
          dsimp only [m_idx]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have hne_fin : (⟨(m_idx : ℕ) % M, Nat.mod_lt _ hM⟩ : Fin M) ≠ j₀ := fun h ↦
          hjj (Fin.ext (hm_mod.symm.trans (congrArg Fin.val h)))
        simp [hne_fin]
      filter_upwards [hae_k] with θ hθ
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
      have hmv : (zakMatrixF M N p q hM hp (g l : lp _ 2) (j : ℤ) θ).mulVec
          (zakColVec M p hM hp (u : lp _ 2) (j : ℤ) θ) r = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun k _ ↦ by rw [hθ k]; simp
      simp [hmv]
    rw [Finset.sum_eq_single j₀ (fun j _ hjj ↦ hother_j j hjj)
      (fun h ↦ False.elim (h (Finset.mem_univ j₀)))] at hinner0
    have hint_v : ∫ θ in Set.Ico (0 : ℝ) 1,
        ∑ k ∈ indexSetK S M p (j₀ : ℤ),
          v_vec θ k * star (clampUnitDisk (v_vec θ k)) = 0 := by
      have hint_conj : ∫ θ in Set.Ico (0 : ℝ) 1,
          star (∑ k : Fin p, v_vec θ k * zakColVec M p hM hp (u : lp _ 2) (j₀ : ℤ) θ k) = 0 := by
        rw [← hinner0]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        rw [hv_vec_def, hZT_j₀_def, hφ_vec_def]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
          Matrix.transpose_apply, Equiv.refl_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm, star_sum]
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Equiv.symm_apply_apply, zakMatrixG_apply, star_sum, star_mul', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hint_unconj : ∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ k : Fin p, v_vec θ k * zakColVec M p hM hp (u : lp _ 2) (j₀ : ℤ) θ k = 0 := by
        have h1 : starRingEnd ℂ (∫ θ in Set.Ico (0 : ℝ) 1,
            ∑ k : Fin p, v_vec θ k * zakColVec M p hM hp (u : lp _ 2) (j₀ : ℤ) θ k) = 0 := by
          rw [← integral_conj]; exact hint_conj
        simpa using congrArg (starRingEnd ℂ) h1
      rw [← hint_unconj]
      refine integral_congr_ae ?_
      have hae_k : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
          ∀ k : Fin p, zakColVec M p hM hp (u : lp _ 2) (j₀ : ℤ) θ k =
            if k ∈ indexSetK S M p (j₀ : ℤ) then star (clampUnitDisk (v_vec θ k)) else 0 := by
        rw [ae_all_iff]; intro k
        let m_idx : Fin (p * M) := ⟨(j₀ : ℕ) + (k : ℕ) * M, by
          have hj := j₀.isLt
          have hk : (k : ℕ) + 1 ≤ p := k.isLt
          have hmul : ((k : ℕ) + 1) * M ≤ p * M := Nat.mul_le_mul_right M hk
          linarith⟩
        filter_upwards [hu_zak m_idx] with θ hθ
        have hm_cast : ((m_idx : ℕ) : ℤ) = (j₀ : ℤ) + (k : ℤ) * (M : ℤ) := by
          simp [m_idx]
        rw [zakColVec_apply, ← hm_cast, hθ, hΨ_def]
        dsimp only
        have hm_mod : (⟨(m_idx : ℕ) % M, Nat.mod_lt _ hM⟩ : Fin M) = j₀ := by
          ext; dsimp only [m_idx]; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
        have hm_div : (⟨(m_idx : ℕ) / M,
            (Nat.div_lt_iff_lt_mul hM).mpr
              (by simpa [Nat.mul_comm] using m_idx.isLt)⟩ : Fin p) = k := by
          ext; dsimp only [m_idx]
          rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt j₀.isLt, zero_add]
        simp only [hm_mod, hm_div, true_and, mem_indexSetK_iff]
        split_ifs <;> simp
      filter_upwards [hae_k] with θ hθ
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hθ k]
        simp [mem_indexSetK_iff.mp hk]
      · intro k _ hk
        rw [hθ k]
        have hk' : ¬ ((j₀ : ℤ) + (k : ℤ) * (M : ℤ) ∈ S) := fun h ↦ hk (mem_indexSetK_iff.mpr h)
        simp [hk']
    have hint_v_int : IntegrableOn (fun θ : ℝ ↦
        ∑ k ∈ indexSetK S M p (j₀ : ℤ),
          v_vec θ k * star (clampUnitDisk (v_vec θ k)))
        (Set.Ico (0 : ℝ) 1) volume := by
      refine integrable_finsetSum _ fun k _ ↦ ?_
      have hint_v : IntegrableOn (fun θ : ℝ ↦ v_vec θ k) (Set.Ico (0 : ℝ) 1) volume := by
        rw [hv_vec_def, hZT_j₀_def, hφ_vec_def]
        dsimp only [Matrix.mulVec, dotProduct]
        refine integrable_finsetSum Finset.univ fun idx _ ↦ ?_
        let lr := finProdFinEquiv.symm idx
        have hg_L2 : MemLp (fun θ : ℝ ↦
            zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀ : ℤ) θ lr.2 k) 2
            ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
          refine (memLp_lift_circleLp
            (zakSlice (p * M) hpM_pos (g lr.1 : lp _ 2)
              ((j₀ : ℤ) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ)))).ae_eq ?_
          filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g lr.1 : lp _ 2)
            ((j₀ : ℤ) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ))] with θ hθ
          simp [zakMatrixF_apply, hθ]
        have hφ_L2 : MemLp (fun θ : ℝ ↦
            (synthesisCircleLp M q hq a lr.1 lr.2 j₀ : UnitCircle → ℂ) (θ : UnitCircle)) 2
            ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
          memLp_lift_circleLp _
        exact hg_L2.integrable_mul hφ_L2
      have hm_clamp : AEStronglyMeasurable
          (fun θ : ℝ ↦ star (clampUnitDisk (v_vec θ k)))
          ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
        (continuous_star.comp continuous_clampUnitDisk).comp_aestronglyMeasurable
          hint_v.aestronglyMeasurable
      exact (hint_v.bdd_mul hm_clamp (c := 1)
        (ae_of_all _ fun θ ↦ by rw [norm_star]; exact norm_clampUnitDisk_le_one _)).congr
        (ae_of_all _ fun θ ↦ mul_comm _ _)
    have hint_re : ∫ θ in Set.Ico (0 : ℝ) 1,
        ∑ k ∈ indexSetK S M p (j₀ : ℤ),
          (star (v_vec θ k) * clampUnitDisk (v_vec θ k)).re = 0 := by
      have hre : Complex.reCLM (∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ k ∈ indexSetK S M p (j₀ : ℤ),
            v_vec θ k * star (clampUnitDisk (v_vec θ k))) = 0 := by
        change (∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ k ∈ indexSetK S M p (j₀ : ℤ),
            v_vec θ k * star (clampUnitDisk (v_vec θ k))).re = 0
        rw [hint_v]; exact Complex.zero_re
      have hcomm : ∫ θ in Set.Ico (0 : ℝ) 1,
          Complex.reCLM (∑ k ∈ indexSetK S M p (j₀ : ℤ),
            v_vec θ k * star (clampUnitDisk (v_vec θ k))) =
          Complex.reCLM (∫ θ in Set.Ico (0 : ℝ) 1,
            ∑ k ∈ indexSetK S M p (j₀ : ℤ),
              v_vec θ k * star (clampUnitDisk (v_vec θ k))) :=
        Complex.reCLM.integral_comp_comm hint_v_int
      have hint_re0 : ∫ θ in Set.Ico (0 : ℝ) 1,
          ∑ k ∈ indexSetK S M p (j₀ : ℤ),
            (v_vec θ k * star (clampUnitDisk (v_vec θ k))).re = 0 := by
        have h1 : ∫ θ in Set.Ico (0 : ℝ) 1,
            Complex.reCLM (∑ k ∈ indexSetK S M p (j₀ : ℤ),
              v_vec θ k * star (clampUnitDisk (v_vec θ k))) = 0 := hcomm.trans hre
        simpa [Complex.re_sum] using h1
      refine Eq.trans ?_ hint_re0
      refine integral_congr_ae (ae_of_all _ fun θ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
      have hstar : star (v_vec θ k * star (clampUnitDisk (v_vec θ k))) =
          star (v_vec θ k) * clampUnitDisk (v_vec θ k) := by
        rw [star_mul, star_star]; ring
      rw [← hstar, Complex.star_def, Complex.conj_re]
    have hnonneg_pt : ∀ z : ℂ, 0 ≤ (star z * clampUnitDisk z).re := by
      intro z
      dsimp only [clampUnitDisk]
      split_ifs with hz
      · have hmul : (star z * z).re = ‖z‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hmul]; exact sq_nonneg _
      · push Not at hz
        have hpos : 0 < ‖z‖ := zero_lt_one.trans hz
        have hmul : (star z * (((‖z‖⁻¹ : ℝ) : ℂ) * z)).re = ‖z‖⁻¹ * ‖z‖ ^ 2 := by
          have h1 : star z * (((‖z‖⁻¹ : ℝ) : ℂ) * z) = ((‖z‖⁻¹ : ℝ) : ℂ) * (star z * z) := by ring
          rw [h1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hmul]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _)
    have hzero_of_re0 : ∀ z : ℂ, (star z * clampUnitDisk z).re = 0 → z = 0 := by
      intro z hre0
      dsimp only [clampUnitDisk] at hre0
      split_ifs at hre0 with hz
      · have hmul : (star z * z).re = ‖z‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hmul] at hre0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre0)
      · push Not at hz
        have hpos : 0 < ‖z‖ := zero_lt_one.trans hz
        have hmul : (star z * (((‖z‖⁻¹ : ℝ) : ℂ) * z)).re = ‖z‖⁻¹ * ‖z‖ ^ 2 := by
          have h1 : star z * (((‖z‖⁻¹ : ℝ) : ℂ) * z) = ((‖z‖⁻¹ : ℝ) : ℂ) * (star z * z) := by ring
          rw [h1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hmul] at hre0
        rcases mul_eq_zero.mp hre0 with hinv0 | hsq0
        · exact False.elim (inv_ne_zero hpos.ne' hinv0)
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hint_f : IntegrableOn
        (fun θ : ℝ ↦ ∑ k ∈ indexSetK S M p (j₀ : ℤ),
          (star (v_vec θ k) * clampUnitDisk (v_vec θ k)).re)
        (Set.Ico (0 : ℝ) 1) volume := by
      refine integrable_finsetSum _ fun k _ ↦ Complex.reCLM.integrable_comp ?_
      have hint_v : IntegrableOn (fun θ : ℝ ↦ v_vec θ k) (Set.Ico (0 : ℝ) 1) volume := by
        rw [hv_vec_def, hZT_j₀_def, hφ_vec_def]
        dsimp only [Matrix.mulVec, dotProduct]
        refine integrable_finsetSum Finset.univ fun idx _ ↦ ?_
        let lr := finProdFinEquiv.symm idx
        have hg_L2 : MemLp (fun θ : ℝ ↦
            zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀ : ℤ) θ lr.2 k) 2
            ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
          refine (memLp_lift_circleLp
            (zakSlice (p * M) hpM_pos (g lr.1 : lp _ 2)
              ((j₀ : ℤ) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ)))).ae_eq ?_
          filter_upwards [zakFun_ae_eq_zakSlice (p * M) hpM_pos (g lr.1 : lp _ 2)
            ((j₀ : ℤ) + (k : ℤ) * (M : ℤ) - (lr.2 : ℤ) * (N : ℤ))] with θ hθ
          simp [zakMatrixF_apply, hθ]
        have hφ_L2 : MemLp (fun θ : ℝ ↦
            (synthesisCircleLp M q hq a lr.1 lr.2 j₀ : UnitCircle → ℂ) (θ : UnitCircle)) 2
            ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
          memLp_lift_circleLp _
        exact hg_L2.integrable_mul hφ_L2
      have hm_clamp : AEStronglyMeasurable
          (fun θ : ℝ ↦ clampUnitDisk (v_vec θ k))
          ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
        continuous_clampUnitDisk.comp_aestronglyMeasurable hint_v.aestronglyMeasurable
      have hint_star_v : IntegrableOn (fun θ : ℝ ↦ star (v_vec θ k)) (Set.Ico (0 : ℝ) 1) volume :=
        Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_v
      exact (hint_star_v.bdd_mul hm_clamp (c := 1)
        (ae_of_all _ fun θ ↦ norm_clampUnitDisk_le_one _)).congr
        (ae_of_all _ fun θ ↦ mul_comm _ _)
    have hae_sum0 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        ∑ k ∈ indexSetK S M p (j₀ : ℤ),
          (star (v_vec θ k) * clampUnitDisk (v_vec θ k)).re = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun θ ↦ Finset.sum_nonneg fun k _ ↦ hnonneg_pt (v_vec θ k))
        hint_f).mp hint_re
    have hae_φ0 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        φ_vec θ = 0 := by
      filter_upwards [hae_sum0, hae_rank_M j₀] with θ hsum0 hrk
      have hv_all0 : ∀ k : Fin p, v_vec θ k = 0 := by
        intro k
        by_cases hk : k ∈ indexSetK S M p (j₀ : ℤ)
        · have hre_le := Finset.single_le_sum
            (f := fun k' ↦ (star (v_vec θ k') * clampUnitDisk (v_vec θ k')).re)
            (fun k' _ ↦ hnonneg_pt (v_vec θ k')) hk
          rw [hsum0] at hre_le
          exact hzero_of_re0 _ (le_antisymm hre_le (hnonneg_pt (v_vec θ k)))
        · rw [hv_vec_def, hZT_j₀_def, hφ_vec_def]
          dsimp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun idx _ ↦ ?_
          let lr := finProdFinEquiv.symm idx
          have hcol0 : zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀ : ℤ) θ lr.2 k = 0 := by
            have hmul := congrFun (congrFun
              (zakMatrixF_mul_projMatrixK hM hp hratio hS (g lr.1) (j₀ : ℤ) θ) lr.2) k
            simp only [Matrix.mul_apply, projMatrixK_apply, hk, ↓reduceIte, ite_self, mul_zero,
              Finset.sum_const_zero] at hmul
            exact hmul.symm
          change ((zakMatrixG M N p q hM hp (fun l ↦ (g l : lp _ 2)) (j₀ : ℤ) θ)ᵀ.submatrix
            (Equiv.refl (Fin p)) finProdFinEquiv.symm k idx) *
            (synthesisCircleLp M q hq a (finProdFinEquiv.symm idx).1
              (finProdFinEquiv.symm idx).2 j₀ : UnitCircle → ℂ) (θ : UnitCircle) = 0
          simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Equiv.refl_apply]
          change zakMatrixF M N p q hM hp (g lr.1 : lp _ 2) (j₀ : ℤ) θ lr.2 k * _ = 0
          rw [hcol0, zero_mul]
      have hZT_rk : (ZT_j₀ θ).rank = L * q := by
        rw [hZT_j₀_def]
        have h1 : ((zakMatrixG M N p q hM hp (fun l ↦ (g l : lp _ 2)) (j₀ : ℤ) θ)ᵀ.submatrix
            (Equiv.refl (Fin p)) finProdFinEquiv.symm).rank =
            (zakMatrixG M N p q hM hp (fun l ↦ (g l : lp _ 2)) (j₀ : ℤ) θ).rank := by
          rw [Matrix.rank_submatrix, Matrix.rank_transpose]
        rw [h1, hrk, mul_comm]
      have hv_fun : (ZT_j₀ θ).mulVec (φ_vec θ) = 0 := funext fun k ↦ by
        have hk := hv_all0 k
        rw [hv_vec_def] at hk
        exact hk
      exact mulVec_eq_zero_of_rank_eq_ncols (ZT_j₀ θ) hZT_rk (φ_vec θ) hv_fun
    have hae_coord0 : ∀ᵐ (θ : ℝ) ∂((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)),
        (synthesisCircleLp M q hq a l₀ r₀ j₀ : UnitCircle → ℂ) (θ : UnitCircle) = 0 := by
      filter_upwards [hae_φ0] with θ hθ
      have hval := congrFun hθ (finProdFinEquiv (l₀, r₀))
      rw [hφ_vec_def] at hval
      simpa using hval
    have hnorm0 : ‖synthesisCircleLp M q hq a l₀ r₀ j₀‖ ^ 2 = 0 := by
      rw [← integral_norm_sq_lift_circleLp]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_coord0] with θ hθ
      simp [hθ]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)

end Papers.arxiv_2409_03423
