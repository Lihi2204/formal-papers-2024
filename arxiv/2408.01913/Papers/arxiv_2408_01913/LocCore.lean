module

public import Papers.arxiv_2408_01913.MainGreen
public import Papers.arxiv_2408_01913.ShnolTheorem

/-!
# Complex-Strip Energy Bridge, Two-Zone Poisson Bound, and Finite-Box Decay

Formalizes the complex-strip energy bridge, two-zone Poisson pointwise bound, finite-box decay
estimate, and near-origin resonance capture shared by the power-law localization (`Theorem 1.2` /
`\ref{apl}`) and dynamical localization (`Theorem 1.3` / `\ref{adl}`) proofs in Yunfeng Shi and Li
Wen, *Green's function estimates for quasi-periodic operators on `ℤ^d` with power-law long-range
hopping* (`arXiv:2408.01913v1`, *Advances in Mathematics* 2025, CC0 1.0).

## Main declarations

- **Lattice-box, Sobolev, and Poisson helpers**: `norm_le_of_mem_latticeBoxFinset`,
  `mem_latticeBoxFinset_of_norm_le`, `one_add_norm_le_mul_self`,
  `sum_finset_opEntry_norm_le_toReal`, `hopping_tsum_le_of_sobolevNorm`,
  `bddAbove_potential_ofReal`, `shiftedOp_eq_zero_of_isGeneralizedEigenpair`,
  `poisson_two_zone_bound`, `scaleN_strictMono_of_five_lt`.
- **Complex-strip energy bridge**: `isGeneralizedEigenpair_of_eigenvector`,
  `mem_image_complexStrip_of_generalizedEigenpair_small`,
  `generalizedEigenpair_mem_image_complexStrip`, `eigenvector_mem_image_complexStrip`.
- **Resonance intersection and box decay**: `exists_good_enlarged_box_of_qSet_disjoint`,
  `box_pointwise_decay_of_resonant_disjoint`, `exists_resonant_near_origin_of_lower_bound`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 5 (generalized-eigenpair
energy bridge and finite-box resonance capture, lines 2674–2735).

## Formalization notes

As documented in `Parameters.lean` (`loc_decay_bound`), the intermediate decay bound on lines
2719 and 2724 replaces `δ_s^{α₁ / 36}` by `δ_s^{α₁ / (45 τ)}` (while `dyn_loc_decay_bound`
and `loc_annulus_decay_bound` hold unconditionally).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Generalized-Eigenpair Complex-Strip Energy Bridge & Two-Zone Poisson Bound -/

section EnergyStripBridge

variable {d : ℕ}

lemma norm_le_of_mem_latticeBoxFinset {N : ℕ} {z : Fin d → ℤ}
    (hz : z ∈ latticeBoxFinset N) : ‖z‖ ≤ (N : ℝ) :=
  (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)).mpr fun i ↦ by
    rw [Int.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast (mem_latticeBoxFinset.mp hz i).1,
      by exact_mod_cast (mem_latticeBoxFinset.mp hz i).2⟩

lemma mem_latticeBoxFinset_of_norm_le {N : ℕ} {z : Fin d → ℤ}
    (hz : ‖z‖ ≤ (N : ℝ)) : z ∈ latticeBoxFinset N :=
  mem_latticeBoxFinset.mpr fun i ↦ by
    have hi := (norm_le_pi_norm z i).trans hz
    rw [Int.norm_eq_abs, abs_le] at hi
    exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

lemma one_add_norm_le_mul_self (m n : Fin d → ℤ) :
    1 + ‖n‖ ≤ (1 + ‖m‖) * (1 + ‖m - n‖) := by
  have h1 : ‖n‖ ≤ ‖m‖ + ‖m - n‖ := by
    calc ‖n‖ = ‖m - (m - n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖m‖ + ‖m - n‖ := norm_sub_le m (m - n)
  nlinarith [norm_nonneg m, norm_nonneg (m - n)]

lemma sum_finset_opEntry_norm_le_toReal {S : Finset (Fin d → ℤ)} {M : L2Op d}
    {m : Fin d → ℤ} {α : ℝ} (hM : sobolevNorm α M < ⊤) :
    ∑ n' ∈ S, ‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α ≤ (sobolevNorm α M).toReal := by
  have hnn : ∀ n' ∈ S, 0 ≤ ‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α := fun n' _ ↦
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [norm_nonneg (m - n')]) _)
  have h1 : ENNReal.ofReal (∑ n' ∈ S, ‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α) ≤
      sobolevNorm α M := by
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    calc ∑ n' ∈ S, ENNReal.ofReal (‖opEntry M m n'‖ * (1 + ‖m - n'‖) ^ α)
        = ∑ n' ∈ S, (‖opEntry M m n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n'‖) ^ α) := by
          refine Finset.sum_congr rfl fun n' _ ↦ ?_
          rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      _ ≤ ∑' n' : Fin d → ℤ,
            (‖opEntry M m n'‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖m - n'‖) ^ α) := sum_le_tsum S
      _ = ∑' k : Fin d → ℤ,
            (‖opEntry M m (m - k)‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α) := by
          rw [← (Equiv.subLeft m).tsum_eq]
          exact tsum_congr fun k ↦ by simp [Equiv.subLeft]
      _ ≤ sobolevNorm α M := by
          rw [sobolevNorm_def]
          refine tsum_le_tsum fun k ↦ mul_le_mul' ?_ le_rfl
          have hk : m = k + (m - k) := (add_sub_cancel k m).symm
          calc (‖opEntry M m (m - k)‖₊ : ℝ≥0∞)
              = (‖opEntry M (k + (m - k)) (m - k)‖₊ : ℝ≥0∞) := by rw [← hk]
            _ ≤ ⨆ l : Fin d → ℤ, (‖opEntry M (k + l) l‖₊ : ℝ≥0∞) :=
                le_iSup (fun l : Fin d → ℤ ↦ (‖opEntry M (k + l) l‖₊ : ℝ≥0∞)) (m - k)
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hM.ne).mpr h1 |>.trans' <| by
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

private lemma diagOp_inv_restrictSub_local {f : (Fin d → ℤ) → ℂ} {Λ : Set (Fin d → ℤ)}
    (hf : BddAbove (Set.range fun n ↦ ‖f n‖))
    (hg : BddAbove (Set.range fun n ↦ ‖Set.indicator Λ (fun k ↦ (f k)⁻¹) n‖))
    (hne : ∀ n ∈ Λ, f n ≠ 0) :
    let D := restrictSub (diagOp f) Λ
    let Dinv := diagOp (Set.indicator Λ fun n ↦ (f n)⁻¹)
    InBlockOp Λ Λ Dinv ∧ Dinv ∘L D = restrictOp Λ ∧ D ∘L Dinv = restrictOp Λ := by
  intro D Dinv
  refine ⟨inBlockOp_iff_opEntry.mpr fun m n hmn ↦ ?_, ext_opEntry fun m n ↦ ?_,
    ext_opEntry fun m n ↦ ?_⟩
  · rw [opEntry_diagOp hg]
    by_cases heq : m = n
    · subst heq; rcases hmn with hm | hm <;> simp [hm]
    · simp [heq]
  · rw [opEntry_comp, tsum_eq_single m (fun k hk ↦ by rw [opEntry_diagOp hg]; simp [Ne.symm hk]),
      opEntry_diagOp hg, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hm : m ∈ Λ
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      by_cases hmn : m = n
      · subst hmn; rw [Set.indicator_of_mem hm, opEntry_diagOp hf]
        simp [inv_mul_cancel₀ (hne m hm)]
      · by_cases hn : n ∈ Λ
        · rw [Set.indicator_of_mem hn, opEntry_diagOp hf]; simp [hmn]
        · rw [Set.indicator_of_notMem hn]; simp [hmn]
    · simp [hm]
  · rw [opEntry_comp, tsum_eq_single n (fun k hk ↦ by rw [opEntry_diagOp hg]; simp [hk]),
      opEntry_diagOp hg, opEntry_restrictSub, opEntry_restrictOp]
    simp only [↓reduceIte]
    by_cases hn : n ∈ Λ
    · rw [Set.indicator_of_mem hn]
      by_cases hmn : m = n
      · subst hmn
        rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, Set.indicator_of_mem hn,
          opEntry_diagOp hf]; simp [mul_inv_cancel₀ (hne m hn)]
      · by_cases hm : m ∈ Λ
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn, Set.indicator_of_mem hm,
            opEntry_diagOp hf]; simp [hmn]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
    · rw [Set.indicator_of_notMem hn, mul_zero]
      by_cases hm : m ∈ Λ
      · rw [Set.indicator_of_mem hm]; simp [show m ≠ n from fun h ↦ hn (h ▸ hm)]
      · rw [Set.indicator_of_notMem hm]

lemma hopping_tsum_le_of_sobolevNorm {α W_norm : ℝ} (hW0 : 0 ≤ W_norm)
    {φ : (Fin d → ℤ) → ℂ} (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW : sobolevNorm α (hoppingOp φ) ≤ ENNReal.ofReal W_norm) :
    Summable (fun k : Fin d → ℤ ↦ ‖φ k‖ * (1 + ‖k‖) ^ α) ∧
      (∑' k : Fin d → ℤ, ‖φ k‖ * (1 + ‖k‖) ^ α) ≤ W_norm := by
  have hW_hop : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α)) ≤
      ENNReal.ofReal W_norm := by rwa [← sobolevNorm_hoppingOp α hφ]
  have hne : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞) * ENNReal.ofReal ((1 + ‖k‖) ^ α)) ≠ ⊤ :=
    (hW_hop.trans_lt ENNReal.ofReal_lt_top).ne
  have hsum : Summable fun k : Fin d → ℤ ↦ ‖φ k‖ * (1 + ‖k‖) ^ α := by
    refine (ENNReal.summable_toReal hne).congr fun k ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith [norm_nonneg k]) _)]
  refine ⟨hsum, ?_⟩
  have h1 : ENNReal.ofReal (∑' k : Fin d → ℤ, ‖φ k‖ * (1 + ‖k‖) ^ α) ≤ ENNReal.ofReal W_norm := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (by linarith [norm_nonneg k]) _)) hsum]
    refine (tsum_le_tsum fun k ↦ ?_).trans hW_hop
    rw [ENNReal.ofReal_mul (norm_nonneg _), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal_iff hW0).mp h1

lemma bddAbove_potential_ofReal {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (ω : Fin d → ℝ) (θ : ℝ) :
    BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖) := by
  rcases (isCosineTypePotentialOn_def R κ₁ κ₂ v).mp hv with ⟨hR, _, _, hper, hana, _⟩
  exact ⟨stripSupNorm R v, by
    rintro _ ⟨n, rfl⟩
    exact norm_le_stripSupNorm hper hana.continuousOn
      (by simpa [Complex.ofReal_add] using ofReal_mem_complexStrip hR.le (θ + dotOmega n ω))⟩

lemma shiftedOp_eq_zero_of_isGeneralizedEigenpair {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {θ : ℝ} {E : ℝ} {ψ : (Fin d → ℤ) → ℂ}
    (hge : IsGeneralizedEigenpair (qpHamiltonian v ω φ ε (θ : ℂ)) E ψ) :
    ∀ n : Fin d → ℤ,
      Summable (fun m ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) n m * ψ m) ∧
      (∑' m, opEntry (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) n m * ψ m) = 0 := by
  obtain ⟨_, _, hge_eq⟩ := (isGeneralizedEigenpair_def _ _ _).mp hge
  intro n
  have hrow := (hge_eq n).1
  have hdiag : Summable fun m : Fin d → ℤ ↦ if m = n then (E : ℂ) * ψ n else 0 :=
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by simp [Finset.notMem_singleton.mp hm]
  have hterm (m : Fin d → ℤ) :
      opEntry (shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)) n m * ψ m =
        opEntry (qpHamiltonian v ω φ ε (θ : ℂ)) n m * ψ m -
          if m = n then (E : ℂ) * ψ n else 0 := by
    rw [shiftedOp_def, opEntry_sub, opEntry_smul, opEntry_one]
    by_cases hmn : m = n
    · subst hmn; simp [sub_mul]
    · simp [hmn, Ne.symm hmn]
  simp_rw [hterm]
  refine ⟨hrow.sub hdiag, ?_⟩
  rw [hrow.tsum_sub hdiag, tsum_ite_eq, (hge_eq n).2, sub_self]

lemma poisson_two_zone_bound {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E : ℂ} {θ : ℝ}
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hvbdd : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v ((θ : ℂ) + (dotOmega n ω : ℂ))‖))
    {ε_max : ℝ} (hε : ‖ε‖ ≤ ε_max)
    {β γ_pow α_G W_norm : ℝ} (hW0 : 0 ≤ W_norm)
    (hd_le_γ : (d : ℝ) ≤ γ_pow) (hγ_le_β : γ_pow ≤ β) (hαG_pos : 0 < α_G)
    (hsum_hop : Summable fun k : Fin d → ℤ ↦ ‖φ k‖ * (1 + ‖k‖) ^ β)
    (htsum_hop : (∑' k : Fin d → ℤ, ‖φ k‖ * (1 + ‖k‖) ^ β) ≤ W_norm)
    {Λ : Finset (Fin d → ℤ)} {n : Fin d → ℤ} (hn : n ∈ Λ)
    (hinv : IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E))
    {ψ : (Fin d → ℤ) → ℂ} {C_ψ : ℝ} (hCψ : 0 ≤ C_ψ)
    (hpoly : ∀ m : Fin d → ℤ, ‖ψ m‖ ≤ C_ψ * (1 + ‖m‖) ^ d)
    (heq : ∀ m : Fin d → ℤ,
      Summable (fun k ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) E) m k * ψ k) ∧
      (∑' k, opEntry (shiftedOp v ω φ ε (θ : ℂ) E) m k * ψ k) = 0)
    {B_G0 B_Gα : ℝ} (hB0 : 0 ≤ B_G0) (hBα : 0 ≤ B_Gα)
    (hG0 : sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
      ENNReal.ofReal B_G0)
    (hGα : sobolevNorm α_G (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
      ENNReal.ofReal B_Gα)
    (P_in : (Fin d → ℤ) → Prop)
    {r_I c_I r_II R_II : ℝ} (hrI : 0 < r_I) (hcI : 0 ≤ c_I) (hrII : 0 < r_II) (hRII : 0 ≤ R_II)
    (hZoneI : ∀ n' ∈ Λ, P_in n' → ∀ n'' ∉ Λ,
      r_I < ‖n' - n''‖ ∧ 1 + ‖n''‖ ≤ c_I * (1 + ‖n' - n''‖))
    (hZoneII_G : ∀ n' ∈ Λ, ¬ P_in n' → r_II < ‖n - n'‖)
    (hZoneII_R : ∀ n' ∈ Λ, ¬ P_in n' → 1 + ‖n'‖ ≤ R_II) :
    ‖ψ n‖ ≤ C_ψ * ε_max * W_norm *
      (B_G0 * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ))) + B_Gα * r_II ^ (-α_G) * R_II ^ (d : ℝ)) := by
  classical
  let T : L2Op d := shiftedOp v ω φ ε (θ : ℂ) E
  let G : L2Op d := greenOp (Λ : Set (Fin d → ℤ)) T
  have hε_nn : 0 ≤ ε_max := (norm_nonneg ε).trans hε
  have hd_le_β : (d : ℝ) ≤ β := hd_le_γ.trans hγ_le_β
  have hentry_off {n' : Fin d → ℤ} (hn' : n' ∈ Λ) (n'' : {y : Fin d → ℤ // y ∉ Λ}) :
      ‖opEntry T n' n''.1‖ ≤ ε_max * ‖φ (n' - n''.1)‖ := by
    have hne : n' ≠ n''.1 := fun h ↦ n''.2 (h ▸ hn')
    dsimp only [T]
    rw [opEntry_shiftedOp ε (θ : ℂ) E hφ hvbdd, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      add_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  have htail_summable {n' : Fin d → ℤ} (hn' : n' ∈ Λ) :
      Summable fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦ ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖ := by
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hmaj : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦
        C_ψ * ε_max * (1 + ‖n'‖) ^ d * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) :=
      (hsum_hop.comp_injective hsub_inj).mul_left (C_ψ * ε_max * (1 + ‖n'‖) ^ d)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n'' ↦ ?_) hmaj
    have h1 : (1 + ‖n''.1‖) ^ d ≤ (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ β := by
      calc (1 + ‖n''.1‖) ^ d ≤ ((1 + ‖n'‖) * (1 + ‖n' - n''.1‖)) ^ d :=
            pow_le_pow_left₀ (by linarith [norm_nonneg n''.1])
              (one_add_norm_le_mul_self n' n''.1) d
        _ = (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by
            rw [mul_pow, Real.rpow_natCast]
        _ ≤ (1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ β :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (n' - n''.1)]) hd_le_β)
              (pow_nonneg (by linarith [norm_nonneg n']) d)
    calc ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖
        ≤ (ε_max * ‖φ (n' - n''.1)‖) * (C_ψ * (1 + ‖n''.1‖) ^ d) :=
          mul_le_mul (hentry_off hn' n'') (hpoly n''.1) (norm_nonneg _) (by positivity)
      _ ≤ (ε_max * ‖φ (n' - n''.1)‖) * (C_ψ * ((1 + ‖n'‖) ^ d * (1 + ‖n' - n''.1‖) ^ β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCψ) (by positivity)
      _ = C_ψ * ε_max * (1 + ‖n'‖) ^ d * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) := by ring
  have hsum_sub_le (n' : Fin d → ℤ) :
      (∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) ≤
        W_norm := by
    let emb : {y : Fin d → ℤ // y ∉ Λ} → (Fin d → ℤ) := fun n'' ↦ n' - n''.1
    have hsub_inj : Function.Injective emb := fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    exact (Summable.tsum_le_tsum_of_inj
      (f := fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦ ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β)
      (g := fun k : Fin d → ℤ ↦ ‖φ k‖ * (1 + ‖k‖) ^ β) emb hsub_inj
      (fun k _ ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith [norm_nonneg k]) _))
      (fun _ ↦ le_rfl) (hsum_hop.comp_injective hsub_inj) hsum_hop).trans htsum_hop
  have htail_I {n' : Fin d → ℤ} (hn' : n' ∈ Λ) (hp : P_in n') :
      (∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖) ≤
        C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ))) * W_norm := by
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hsum_comp := hsum_hop.comp_injective hsub_inj
    have hterm (n'' : {y : Fin d → ℤ // y ∉ Λ}) :
        ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖ ≤
          (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ)))) *
            (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) := by
      obtain ⟨hdist, hc⟩ := hZoneI n' hn' hp n''.1 n''.2
      have hpow_d : (1 + ‖n''.1‖) ^ d ≤ c_I ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by
        calc (1 + ‖n''.1‖) ^ d ≤ (c_I * (1 + ‖n' - n''.1‖)) ^ d :=
              pow_le_pow_left₀ (by linarith [norm_nonneg n''.1]) hc d
          _ = c_I ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by rw [mul_pow, Real.rpow_natCast]
      have h1pos : 0 < 1 + ‖n' - n''.1‖ := by linarith [norm_nonneg (n' - n''.1)]
      have hge1 : 1 ≤ 1 + ‖n' - n''.1‖ := by linarith [norm_nonneg (n' - n''.1)]
      have hrp : r_I ^ (γ_pow - (d : ℝ)) ≤ (1 + ‖n' - n''.1‖) ^ (γ_pow - (d : ℝ)) :=
        Real.rpow_le_rpow hrI.le (by linarith) (sub_nonneg.mpr hd_le_γ)
      have hone_le : 1 ≤ r_I ^ (-(γ_pow - (d : ℝ))) * (1 + ‖n' - n''.1‖) ^ (γ_pow - (d : ℝ)) := by
        have hinv : r_I ^ (-(γ_pow - (d : ℝ))) * r_I ^ (γ_pow - (d : ℝ)) = 1 := by
          rw [← Real.rpow_add hrI, neg_add_cancel, Real.rpow_zero]
        calc (1 : ℝ) = r_I ^ (-(γ_pow - (d : ℝ))) * r_I ^ (γ_pow - (d : ℝ)) := hinv.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hrp (by positivity)
      have hcomb : (1 + ‖n' - n''.1‖) ^ (d : ℝ) ≤
          r_I ^ (-(γ_pow - (d : ℝ))) * (1 + ‖n' - n''.1‖) ^ β := by
        calc (1 + ‖n' - n''.1‖) ^ (d : ℝ)
            ≤ (1 + ‖n' - n''.1‖) ^ (d : ℝ) *
                (r_I ^ (-(γ_pow - (d : ℝ))) * (1 + ‖n' - n''.1‖) ^ (γ_pow - (d : ℝ))) :=
              le_mul_of_one_le_right (Real.rpow_nonneg h1pos.le _) hone_le
          _ = r_I ^ (-(γ_pow - (d : ℝ))) * (1 + ‖n' - n''.1‖) ^ γ_pow := by
              rw [mul_left_comm, ← Real.rpow_add h1pos]; congr 2; ring
          _ ≤ r_I ^ (-(γ_pow - (d : ℝ))) * (1 + ‖n' - n''.1‖) ^ β :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hge1 hγ_le_β) (by positivity)
      calc ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖
          ≤ (ε_max * ‖φ (n' - n''.1)‖) * (C_ψ * (1 + ‖n''.1‖) ^ d) :=
            mul_le_mul (hentry_off hn' n'') (hpoly n''.1) (norm_nonneg _) (by positivity)
        _ ≤ (ε_max * ‖φ (n' - n''.1)‖) * (C_ψ * (c_I ^ d * (1 + ‖n' - n''.1‖) ^ (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_d hCψ) (by positivity)
        _ ≤ (ε_max * ‖φ (n' - n''.1)‖) *
              (C_ψ * (c_I ^ d * (r_I ^ (-(γ_pow - (d : ℝ))) * (1 + ‖n' - n''.1‖) ^ β))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb (by positivity)) hCψ)
              (by positivity)
        _ = (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ)))) *
              (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) := by ring
    calc (∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖)
        ≤ ∑' n'' : {y : Fin d → ℤ // y ∉ Λ},
            (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ)))) *
              (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) :=
          (htail_summable hn').tsum_le_tsum hterm (hsum_comp.mul_left _)
      _ = (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ)))) *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β :=
          tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum_sub_le n') (by positivity)
  have htail_II {n' : Fin d → ℤ} (hn' : n' ∈ Λ) (hnp : ¬ P_in n') :
      (∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖) ≤
        C_ψ * ε_max * R_II ^ (d : ℝ) * W_norm := by
    have hsub_inj : Function.Injective (fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦ n' - n''.1) :=
      fun a b hab ↦ Subtype.ext (sub_right_injective hab)
    have hsum_comp := hsum_hop.comp_injective hsub_inj
    have hR := hZoneII_R n' hn' hnp
    have hterm (n'' : {y : Fin d → ℤ // y ∉ Λ}) :
        ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖ ≤
          (C_ψ * ε_max * R_II ^ (d : ℝ)) * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) := by
      have h1 : (1 + ‖n''.1‖) ^ d ≤ R_II ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ β := by
        calc (1 + ‖n''.1‖) ^ d ≤ ((1 + ‖n'‖) * (1 + ‖n' - n''.1‖)) ^ d :=
              pow_le_pow_left₀ (by linarith [norm_nonneg n''.1])
                (one_add_norm_le_mul_self n' n''.1) d
          _ ≤ (R_II * (1 + ‖n' - n''.1‖)) ^ d :=
              pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right hR (by linarith [norm_nonneg (n' - n''.1)])) d
          _ = R_II ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ (d : ℝ) := by
              rw [mul_pow, Real.rpow_natCast, Real.rpow_natCast]
          _ ≤ R_II ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ β :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le
                  (by linarith [norm_nonneg (n' - n''.1)]) hd_le_β)
                (by positivity)
      calc ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖
          ≤ (ε_max * ‖φ (n' - n''.1)‖) * (C_ψ * (1 + ‖n''.1‖) ^ d) :=
            mul_le_mul (hentry_off hn' n'') (hpoly n''.1) (norm_nonneg _) (by positivity)
        _ ≤ (ε_max * ‖φ (n' - n''.1)‖) * (C_ψ * (R_II ^ (d : ℝ) * (1 + ‖n' - n''.1‖) ^ β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCψ) (by positivity)
        _ = (C_ψ * ε_max * R_II ^ (d : ℝ)) * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) := by
            ring
    calc (∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖)
        ≤ ∑' n'' : {y : Fin d → ℤ // y ∉ Λ},
            (C_ψ * ε_max * R_II ^ (d : ℝ)) * (‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β) :=
          (htail_summable hn').tsum_le_tsum hterm (hsum_comp.mul_left _)
      _ = (C_ψ * ε_max * R_II ^ (d : ℝ)) *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖φ (n' - n''.1)‖ * (1 + ‖n' - n''.1‖) ^ β :=
          tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum_sub_le n') (by positivity)
  have hpoi := poisson_identity_pointwise heq hinv hn
  have hpoi_norm : ‖ψ n‖ ≤ ∑ n' ∈ Λ, ‖opEntry G n n'‖ *
      ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖ := by
    rw [hpoi, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n' hn' ↦ ?_)
    have hsumm_n : Summable fun n'' : {y : Fin d → ℤ // y ∉ Λ} ↦
        ‖opEntry G n n' * opEntry T n' n''.1 * ψ n''.1‖ :=
      ((htail_summable hn').mul_left ‖opEntry G n n'‖).congr fun n'' ↦ by simp [mul_assoc]
    refine (norm_tsum_le_tsum_norm hsumm_n).trans_eq ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n'' ↦ by simp [mul_assoc]
  rw [← Finset.sum_filter_add_sum_filter_not Λ P_in] at hpoi_norm
  have hg0_real : (sobolevNorm 0 G).toReal ≤ B_G0 := ENNReal.toReal_le_of_le_ofReal hB0 hG0
  have hgα_real : (sobolevNorm α_G G).toReal ≤ B_Gα := ENNReal.toReal_le_of_le_ofReal hBα hGα
  have hsum_I : (∑ n' ∈ Λ.filter P_in, ‖opEntry G n n'‖ *
      ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖) ≤
      C_ψ * ε_max * W_norm * (B_G0 * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ)))) := by
    have hG_sum : ∑ n' ∈ Λ.filter P_in, ‖opEntry G n n'‖ ≤ (sobolevNorm 0 G).toReal := by
      simpa using sum_finset_opEntry_norm_le_toReal (S := Λ.filter P_in) (M := G) (m := n)
        (α := 0) (hG0.trans_lt ENNReal.ofReal_lt_top)
    calc (∑ n' ∈ Λ.filter P_in, ‖opEntry G n n'‖ *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖)
        ≤ ∑ n' ∈ Λ.filter P_in,
            ‖opEntry G n n'‖ * (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ))) * W_norm) :=
          Finset.sum_le_sum fun n' hn' ↦ mul_le_mul_of_nonneg_left
            (htail_I (Finset.mem_filter.mp hn').1 (Finset.mem_filter.mp hn').2) (norm_nonneg _)
      _ = (∑ n' ∈ Λ.filter P_in, ‖opEntry G n n'‖) *
            (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ))) * W_norm) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ B_G0 * (C_ψ * ε_max * c_I ^ d * r_I ^ (-(γ_pow - (d : ℝ))) * W_norm) :=
          mul_le_mul_of_nonneg_right (hG_sum.trans hg0_real) (by positivity)
      _ = _ := by ring
  have hsum_II : (∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G n n'‖ *
      ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖) ≤
      C_ψ * ε_max * W_norm * (B_Gα * r_II ^ (-α_G) * R_II ^ (d : ℝ)) := by
    have hG_weighted : ∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G n n'‖ ≤
        r_II ^ (-α_G) * (sobolevNorm α_G G).toReal := by
      have hw : ∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G n n'‖ ≤
          r_II ^ (-α_G) * ∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'),
            ‖opEntry G n n'‖ * (1 + ‖n - n'‖) ^ α_G := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n' hn' ↦ ?_
        have hgt := hZoneII_G n' (Finset.mem_filter.mp hn').1 (Finset.mem_filter.mp hn').2
        have hrp : r_II ^ α_G ≤ (1 + ‖n - n'‖) ^ α_G :=
          Real.rpow_le_rpow hrII.le (by linarith) hαG_pos.le
        have h1 : 1 ≤ r_II ^ (-α_G) * (1 + ‖n - n'‖) ^ α_G := by
          have hinv : r_II ^ (-α_G) * r_II ^ α_G = 1 := by
            rw [← Real.rpow_add hrII, neg_add_cancel, Real.rpow_zero]
          calc (1 : ℝ) = r_II ^ (-α_G) * r_II ^ α_G := hinv.symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hrp (by positivity)
        calc ‖opEntry G n n'‖ = ‖opEntry G n n'‖ * 1 := (mul_one _).symm
          _ ≤ ‖opEntry G n n'‖ * (r_II ^ (-α_G) * (1 + ‖n - n'‖) ^ α_G) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          _ = r_II ^ (-α_G) * (‖opEntry G n n'‖ * (1 + ‖n - n'‖) ^ α_G) := by ring
      exact hw.trans (mul_le_mul_of_nonneg_left
        (sum_finset_opEntry_norm_le_toReal (hGα.trans_lt ENNReal.ofReal_lt_top)) (by positivity))
    calc (∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G n n'‖ *
            ∑' n'' : {y : Fin d → ℤ // y ∉ Λ}, ‖opEntry T n' n''.1‖ * ‖ψ n''.1‖)
        ≤ ∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'),
            ‖opEntry G n n'‖ * (C_ψ * ε_max * R_II ^ (d : ℝ) * W_norm) :=
          Finset.sum_le_sum fun n' hn' ↦ mul_le_mul_of_nonneg_left
            (htail_II (Finset.mem_filter.mp hn').1 (Finset.mem_filter.mp hn').2) (norm_nonneg _)
      _ = (∑ n' ∈ Λ.filter (fun n' ↦ ¬ P_in n'), ‖opEntry G n n'‖) *
            (C_ψ * ε_max * R_II ^ (d : ℝ) * W_norm) := (Finset.sum_mul _ _ _).symm
      _ ≤ (r_II ^ (-α_G) * B_Gα) * (C_ψ * ε_max * R_II ^ (d : ℝ) * W_norm) :=
          mul_le_mul (hG_weighted.trans (mul_le_mul_of_nonneg_left hgα_real (by positivity)))
            le_rfl (by positivity) (by positivity)
      _ = _ := by ring
  calc ‖ψ n‖ ≤ _ := hpoi_norm
    _ ≤ _ := add_le_add hsum_I hsum_II
    _ = _ := by ring

/-- Any nonzero `ℓ²(ℤ^d)` eigenvector `H ψ = (E : ℂ) • ψ` yields a polynomially bounded
generalized eigenpair upon rescaling by `(‖ψ‖ + 1)⁻¹`. -/
theorem isGeneralizedEigenpair_of_eigenvector (H : L2Op d) {E : ℝ} {ψ : L2Lattice d}
    (hψ_ne : ψ ≠ 0) (heig : H ψ = (E : ℂ) • ψ) :
    IsGeneralizedEigenpair H E (fun n ↦ (((‖ψ‖ + 1 : ℝ) : ℂ))⁻¹ * ψ n) := by
  let c : ℂ := (((‖ψ‖ + 1 : ℝ) : ℂ))⁻¹
  have hc_pos : 0 < ‖ψ‖ + 1 := by positivity
  have hc_ne : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  refine (isGeneralizedEigenpair_def H E _).mpr ⟨fun h0 ↦ hψ_ne ?_, fun n ↦ ?_, fun m ↦ ?_⟩
  · ext n
    exact (mul_eq_zero.mp (congrFun h0 n)).resolve_left hc_ne
  · have hcoord : ‖ψ n‖ ≤ ‖ψ‖ := by
      rw [← inner_deltaBasis_left n ψ]
      exact (norm_inner_le_norm (deltaBasis n) ψ).trans_eq (by rw [norm_deltaBasis, one_mul])
    have hmul : ‖c * ψ n‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
        inv_mul_le_iff₀ hc_pos, mul_one]
      linarith
    exact hmul.trans (one_le_pow₀ (by linarith [norm_nonneg n]))
  · have hs : HasSum (fun n ↦ opEntry H m n * (c * ψ n)) (c * (H ψ m)) := by
      have h1 := (hasSum_opEntry_mul H ψ m).mul_left c
      exact h1.congr_fun fun n ↦ by ring
    refine ⟨hs.summable, hs.tsum_eq.trans ?_⟩
    rw [heig, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Complex-strip energy bridge for generalized eigenpairs under an explicit distance threshold
`η_v > 0` for `v '' complexStrip (R / 2)`: if `4 * tameConst 2 α₀ * ‖ε‖ * W_norm ≤ η_v`, then
every generalized eigenvalue `E : ℝ` of `qpHamiltonian v ω φ ε (θ : ℂ)` lies in
`v '' complexStrip (R / 2)`. -/
theorem mem_image_complexStrip_of_generalizedEigenpair_small {R κ₁ κ₂ α₀ W_norm η_v : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hdα₀ : (d : ℝ) < α₀)
    (hW0 : 0 ≤ W_norm) (hη : 0 < η_v)
    (hstrip : ∀ E : ℂ, (∃ x : ℝ, ‖E - v (x : ℂ)‖ ≤ η_v) →
      ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = E)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ) {E : ℝ} {ψ : (Fin d → ℤ) → ℂ}
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW : sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    (hsmall : 4 * tameConst 2 α₀ * ‖ε‖ * W_norm ≤ η_v)
    (hge : IsGeneralizedEigenpair (qpHamiltonian v ω φ ε (θ : ℂ)) E ψ) :
    ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = (E : ℂ) := by
  classical
  obtain ⟨hge_ne, hge_poly, _⟩ := (isGeneralizedEigenpair_def _ _ _).mp hge
  by_contra hnot
  have hgap : ∀ x : ℝ, η_v < ‖v (x : ℂ) - (E : ℂ)‖ := fun x ↦ by
    by_contra hle; push Not at hle
    exact hnot (hstrip (E : ℂ) ⟨x, by rwa [norm_sub_rev]⟩)
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hdα₀
  have hvbdd := bddAbove_potential_ofReal hv ω θ
  let f : (Fin d → ℤ) → ℂ := fun n ↦ v ((θ : ℂ) + (dotOmega n ω : ℂ)) - (E : ℂ)
  have hfbdd : BddAbove (Set.range fun n ↦ ‖f n‖) := bddAbove_potential_sub_const (E : ℂ) hvbdd
  have hf_lb (n : Fin d → ℤ) : η_v < ‖f n‖ := by
    simpa [f, Complex.ofReal_add] using hgap (θ + dotOmega n ω)
  obtain ⟨hsum_hop, htsum_hop_le⟩ := hopping_tsum_le_of_sobolevNorm hW0 hφ hW
  have heq_T := shiftedOp_eq_zero_of_isGeneralizedEigenpair hge
  have hψ_ne : ∃ m : Fin d → ℤ, ψ m ≠ 0 := by
    by_contra hall; push Not at hall
    exact hge_ne (funext hall)
  obtain ⟨m, hm_ne⟩ := hψ_ne
  let T : L2Op d := shiftedOp v ω φ ε (θ : ℂ) (E : ℂ)
  have hW_sub_le (β : ℝ) (hβ : β ≤ α₀) :
      sobolevNorm β (hoppingOp φ) ≤ ENNReal.ofReal W_norm :=
    (sobolevNorm_mono hβ _).trans hW
  have hsmall_k : 2 * tameConst 2 α₀ * ‖ε‖ * η_v⁻¹ * W_norm ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hsmall (inv_pos.mpr hη).le
    rw [mul_inv_cancel₀ hη.ne'] at hmul; linarith
  have htame_ge1 : 1 ≤ tameConst 2 α₀ := one_le_tameConst (by omega) α₀
  have hbox_green (N : ℕ) :
      let Λ : Set (Fin d → ℤ) := (latticeBoxFinset (d := d) N : Set (Fin d → ℤ))
      IsInvertibleOn Λ T ∧
      sobolevNorm 0 (greenOp Λ T) ≤ ENNReal.ofReal (2 * η_v⁻¹) ∧
      sobolevNorm α₀ (greenOp Λ T) ≤ ENNReal.ofReal (zeroGoodConst α₀ * η_v⁻¹) := by
    intro Λ
    let g : (Fin d → ℤ) → ℂ := Set.indicator Λ fun n ↦ (f n)⁻¹
    have hg_norm (n : Fin d → ℤ) : ‖g n‖ ≤ η_v⁻¹ := by
      by_cases hn : n ∈ Λ
      · simp only [g, Set.indicator_of_mem hn, norm_inv]
        exact inv_anti₀ hη (hf_lb n).le
      · simp only [g, Set.indicator_of_notMem hn, norm_zero]; positivity
    have hgbdd : BddAbove (Set.range fun n ↦ ‖g n‖) :=
      ⟨η_v⁻¹, by rintro _ ⟨n, rfl⟩; exact hg_norm n⟩
    let D : L2Op d := restrictSub (diagOp f) Λ
    let Dinv : L2Op d := diagOp g
    let W : L2Op d := restrictSub (ε • hoppingOp φ) Λ
    have hT_split : restrictSub T Λ = D + W := by
      rw [show T = ε • hoppingOp φ + diagOp f from
        shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε (θ : ℂ) (E : ℂ) hvbdd]
      simp only [D, W, restrictSub_def, ContinuousLinearMap.add_comp,
        ContinuousLinearMap.comp_add, add_comm]
    obtain ⟨hDinv_blk, hDinv_D, hD_Dinv⟩ := diagOp_inv_restrictSub_local hfbdd hgbdd
      fun n _ ↦ norm_pos_iff.mp (hη.trans (hf_lb n))
    have hDinv_norm (β : ℝ) : sobolevNorm β Dinv ≤ ENNReal.ofReal (η_v⁻¹) := by
      rw [sobolevNorm_diagOp β hgbdd]
      exact iSup_le fun n ↦ by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact ENNReal.ofReal_le_ofReal (hg_norm n)
    have hW_norm (β : ℝ) (hβ : β ≤ α₀) : sobolevNorm β W ≤ ENNReal.ofReal (‖ε‖ * W_norm) :=
      calc sobolevNorm β W ≤ sobolevNorm β (ε • hoppingOp φ) := sobolevNorm_restrictSub_le β _ Λ
        _ = (‖ε‖₊ : ℝ≥0∞) * sobolevNorm β (hoppingOp φ) := sobolevNorm_smul β ε _
        _ ≤ (‖ε‖₊ : ℝ≥0∞) * ENNReal.ofReal W_norm := by gcongr; exact hW_sub_le β hβ
        _ = ENNReal.ofReal (‖ε‖ * W_norm) := by
            rw [ENNReal.ofReal_mul (norm_nonneg ε), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
    let K : L2Op d := Dinv ∘L W
    have hK_blk : InBlockOp Λ Λ K := inBlockOp_comp hDinv_blk (inBlockOp_restrictSub _ Λ)
    have hK0 : sobolevNorm 0 K ≤ ENNReal.ofReal (1 / 2) := by
      have hmul_le : η_v⁻¹ * (‖ε‖ * W_norm) ≤ 1 / 2 := by
        have hpos : 0 ≤ ‖ε‖ * η_v⁻¹ * W_norm := by positivity
        nlinarith
      calc sobolevNorm 0 K ≤ sobolevNorm 0 Dinv * sobolevNorm 0 W := sobolevNorm_zero_comp_le _ _
        _ ≤ ENNReal.ofReal (η_v⁻¹) * ENNReal.ofReal (‖ε‖ * W_norm) :=
            mul_le_mul' (hDinv_norm 0) (hW_norm 0 hα₀_pos.le)
        _ = ENNReal.ofReal (η_v⁻¹ * (‖ε‖ * W_norm)) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hmul_le
    have hKα : sobolevNorm α₀ K ≤ ENNReal.ofReal (1 / 2) :=
      calc sobolevNorm α₀ K
          ≤ ENNReal.ofReal (tameConst 2 α₀) *
              (sobolevNorm 0 W * sobolevNorm α₀ Dinv + sobolevNorm 0 Dinv * sobolevNorm α₀ W) :=
            sobolevNorm_comp_le hα₀_pos.le Dinv W
        _ ≤ ENNReal.ofReal (tameConst 2 α₀) *
              (ENNReal.ofReal (‖ε‖ * W_norm) * ENNReal.ofReal (η_v⁻¹) +
                ENNReal.ofReal (η_v⁻¹) * ENNReal.ofReal (‖ε‖ * W_norm)) := by
            gcongr; exacts [hW_norm 0 hα₀_pos.le, hDinv_norm α₀, hDinv_norm 0, hW_norm α₀ le_rfl]
        _ = ENNReal.ofReal (2 * tameConst 2 α₀ * ‖ε‖ * η_v⁻¹ * W_norm) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (tameConst_pos (by omega) α₀).le]; congr 1; ring
        _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hsmall_k
    obtain ⟨S, hS_blk, hS_L, hS_R, hS0, hSα⟩ := one_add_inv_sobolevNorm_le hK_blk hK0
    let G : L2Op d := S ∘L Dinv
    have hG_blk : InBlockOp Λ Λ G := inBlockOp_comp hS_blk hDinv_blk
    have hDW_eq : D + W = D ∘L (restrictOp Λ + K) := by
      rw [ContinuousLinearMap.comp_add,
        inBlockOp_comp_restrictOp_right (inBlockOp_restrictSub _ Λ),
        ← ContinuousLinearMap.comp_assoc, hD_Dinv,
        inBlockOp_comp_restrictOp_left (inBlockOp_restrictSub _ Λ)]
    have hG_L : G ∘L restrictSub T Λ = restrictOp Λ := by
      rw [hT_split, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_add, hDinv_D, hS_L]
    have hG_R : restrictSub T Λ ∘L G = restrictOp Λ := by
      rw [hT_split, hDW_eq, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc (restrictOp Λ + K), hS_R,
        inBlockOp_comp_restrictOp_left hDinv_blk, hD_Dinv]
    refine ⟨(isInvertibleOn_def Λ T).mpr ⟨G, hG_blk, hG_L, hG_R⟩, ?_, ?_⟩
    · rw [← greenOp_unique hG_blk hG_L hG_R]
      calc sobolevNorm 0 G
          ≤ sobolevNorm 0 S * sobolevNorm 0 Dinv := sobolevNorm_zero_comp_le S Dinv
        _ ≤ 2 * ENNReal.ofReal (η_v⁻¹) := mul_le_mul' hS0 (hDinv_norm 0)
        _ = ENNReal.ofReal (2 * η_v⁻¹) := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
    · rw [← greenOp_unique hG_blk hG_L hG_R]
      let C₁ : ℝ≥0∞ := ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α₀ / 2 ^ i)
      have hSα' : sobolevNorm α₀ S ≤ 1 + C₁ := by
        have hhalf : ENNReal.ofReal (1 / 2) ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        calc sobolevNorm α₀ S ≤ 1 + C₁ * sobolevNorm α₀ K := hSα α₀ hα₀_pos.le
          _ ≤ 1 + C₁ * 1 := by gcongr; exact hKα.trans hhalf
          _ = 1 + C₁ := by rw [mul_one]
      have hC₁_le : C₁ ≤
          ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α₀ / 2 ^ i) :=
        tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal <| by
          have h1 : tameConst (i + 1) α₀ ≤ tameConst (2 * (i + 1)) α₀ := by
            rw [tameConst_mul]
            exact le_mul_of_one_le_left (tameConst_pos (Nat.succ_pos i) α₀).le htame_ge1
          gcongr
      calc sobolevNorm α₀ G
          ≤ ENNReal.ofReal (tameConst 2 α₀) *
              (sobolevNorm 0 Dinv * sobolevNorm α₀ S + sobolevNorm 0 S * sobolevNorm α₀ Dinv) :=
            sobolevNorm_comp_le hα₀_pos.le S Dinv
        _ ≤ ENNReal.ofReal (tameConst 2 α₀) *
              (ENNReal.ofReal (η_v⁻¹) * (1 + C₁) + 2 * ENNReal.ofReal (η_v⁻¹)) := by
            gcongr; exacts [hDinv_norm 0, hDinv_norm α₀]
        _ = ENNReal.ofReal (tameConst 2 α₀) * (3 + C₁) * ENNReal.ofReal (η_v⁻¹) := by ring
        _ ≤ pertConst α₀ * ENNReal.ofReal (η_v⁻¹) := by rw [pertConst_def]; gcongr
        _ = ENNReal.ofReal (zeroGoodConst α₀ * η_v⁻¹) := by
            rw [zeroGoodConst_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (pertConst_lt_top α₀).ne]
  let K_c : ℝ := (2 * 2 ^ d * 2 ^ (α₀ - (d : ℝ)) + zeroGoodConst α₀ * 4 ^ α₀ * 2 ^ d) *
    η_v⁻¹ * ‖ε‖ * W_norm
  have hN_bound (N : ℕ) (hN_ge : 4 * ‖m‖ + 4 ≤ (N : ℝ)) :
      ‖ψ m‖ ≤ K_c * (N : ℝ) ^ (-(α₀ - (d : ℝ))) := by
    let Λ_N : Finset (Fin d → ℤ) := latticeBoxFinset N
    have hm_mem : m ∈ Λ_N := mem_latticeBoxFinset_of_norm_le (by linarith [norm_nonneg m])
    obtain ⟨hinv, hg0_le, hgα_le⟩ := hbox_green N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith [norm_nonneg m]
    have hpoi := poisson_two_zone_bound hφ hvbdd le_rfl hW0 hdα₀.le le_rfl hα₀_pos
      hsum_hop htsum_hop_le hm_mem hinv zero_le_one
      (fun k ↦ by simpa using hge_poly k) heq_T
      (by positivity) (mul_nonneg (zeroGoodConst_pos α₀).le (by positivity))
      hg0_le hgα_le (fun n' ↦ ‖n'‖ ≤ (N : ℝ) / 2)
      (r_I := (N : ℝ) / 2) (c_I := 2) (r_II := (N : ℝ) / 4) (R_II := 2 * (N : ℝ))
      (by positivity) (by norm_num) (by positivity) (by positivity)
      (fun n' _ hn'_le n'' hn'' ↦ by
        have hn''_gt : (N : ℝ) < ‖n''‖ := by
          by_contra hle; push Not at hle; exact hn'' (mem_latticeBoxFinset_of_norm_le hle)
        have htri : ‖n''‖ ≤ ‖n' - n''‖ + ‖n'‖ := by
          have h := norm_sub_le n' (n' - n''); rw [sub_sub_cancel, add_comm] at h; exact h
        exact ⟨by linarith, by linarith⟩)
      (fun n' _ hn'_gt ↦ by
        have hgt : (N : ℝ) / 2 < ‖n'‖ := lt_of_not_ge hn'_gt
        have htri : ‖n'‖ ≤ ‖m‖ + ‖m - n'‖ := by
          calc ‖n'‖ = ‖m + (n' - m)‖ := by rw [add_sub_cancel]
            _ ≤ ‖m‖ + ‖n' - m‖ := norm_add_le _ _
            _ = ‖m‖ + ‖m - n'‖ := by rw [norm_sub_rev]
        linarith)
      (fun n' hn' _ ↦ by linarith [norm_le_of_mem_latticeBoxFinset hn', norm_nonneg m])
    refine hpoi.trans_eq ?_
    have hr1 : ((N : ℝ) / 2) ^ (-(α₀ - (d : ℝ))) =
        2 ^ (α₀ - (d : ℝ)) * (N : ℝ) ^ (-(α₀ - (d : ℝ))) := by
      rw [Real.div_rpow hN_pos.le (by norm_num), Real.rpow_neg hN_pos.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv, mul_comm]
    have hr2 : ((N : ℝ) / 4) ^ (-α₀) = 4 ^ α₀ * (N : ℝ) ^ (-α₀) := by
      rw [Real.div_rpow hN_pos.le (by norm_num), Real.rpow_neg hN_pos.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv, inv_inv, mul_comm]
    have hmul_pow : (2 * (N : ℝ)) ^ (d : ℝ) = 2 ^ d * (N : ℝ) ^ (d : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hN_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    have hN_comb : (N : ℝ) ^ (-α₀) * (N : ℝ) ^ (d : ℝ) = (N : ℝ) ^ (-(α₀ - (d : ℝ))) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    rw [hr1, hr2, hmul_pow]
    calc 1 * ‖ε‖ * W_norm *
          (2 * η_v⁻¹ * 2 ^ d * (2 ^ (α₀ - (d : ℝ)) * (N : ℝ) ^ (-(α₀ - (d : ℝ)))) +
            zeroGoodConst α₀ * η_v⁻¹ * (4 ^ α₀ * (N : ℝ) ^ (-α₀)) *
              (2 ^ d * (N : ℝ) ^ (d : ℝ)))
        = 1 * ‖ε‖ * W_norm *
            (2 * η_v⁻¹ * 2 ^ d * (2 ^ (α₀ - (d : ℝ)) * (N : ℝ) ^ (-(α₀ - (d : ℝ)))) +
              zeroGoodConst α₀ * η_v⁻¹ * 4 ^ α₀ * 2 ^ d *
                ((N : ℝ) ^ (-α₀) * (N : ℝ) ^ (d : ℝ))) := by ring
      _ = K_c * (N : ℝ) ^ (-(α₀ - (d : ℝ))) := by rw [hN_comb]; dsimp only [K_c]; ring
  have htend : Tendsto (fun N : ℕ ↦ K_c * (N : ℝ) ^ (-(α₀ - (d : ℝ)))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (sub_pos.mpr hdα₀)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, Function.comp_apply] using h1.const_mul K_c
  have hle0 : ‖ψ m‖ ≤ 0 := ge_of_tendsto htend <| eventually_atTop.mpr
    ⟨Nat.ceil (4 * ‖m‖ + 4), fun N hN ↦ hN_bound N ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))⟩
  exact hm_ne (norm_le_zero_iff.mp hle0)

/-- Complex-strip energy bridge for generalized eigenpairs: for any cosine-type potential `v`,
`α₀ > d`, and hopping bound `W_norm ≥ 0`, there exists `ε_strip > 0` such that whenever
`sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm` and `‖ε‖ ≤ ε_strip`, every generalized
eigenvalue `E : ℝ` of `qpHamiltonian v ω φ ε (θ : ℂ)` lies in `v '' complexStrip (R / 2)`. -/
theorem generalizedEigenpair_mem_image_complexStrip {R κ₁ κ₂ α₀ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hdα₀ : (d : ℝ) < α₀)
    (hW0 : 0 ≤ W_norm) :
    ∃ ε_strip > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ) {E : ℝ}
      {ψ : (Fin d → ℤ) → ℂ},
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm → ‖ε‖ ≤ ε_strip →
      IsGeneralizedEigenpair (qpHamiltonian v ω φ ε (θ : ℂ)) E ψ →
      ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = (E : ℂ) := by
  obtain ⟨η_v, hη_v, hstrip⟩ := exists_mem_image_complexStrip_of_dist_le hv
  have htame_pos : 0 < tameConst 2 α₀ := tameConst_pos (by omega) α₀
  let ε_strip : ℝ := η_v / (4 * tameConst 2 α₀ * (W_norm + 1))
  refine ⟨ε_strip, by positivity, ?_⟩
  intro ω φ ε θ E ψ hφ hW hε hge
  have hsmall : 4 * tameConst 2 α₀ * ‖ε‖ * W_norm ≤ η_v := by
    have hmul : 4 * tameConst 2 α₀ * ‖ε‖ * W_norm ≤
        4 * tameConst 2 α₀ * ε_strip * (W_norm + 1) := by gcongr; linarith
    have heq : 4 * tameConst 2 α₀ * ε_strip * (W_norm + 1) = η_v := by
      dsimp only [ε_strip]; field_simp [(by positivity : (0 : ℝ) < W_norm + 1).ne', htame_pos.ne']
    exact hmul.trans_eq heq
  exact mem_image_complexStrip_of_generalizedEigenpair_small hv hdα₀ hW0 hη_v hstrip θ hφ hW
    hsmall hge

/-- Complex-strip energy bridge for `ℓ²(ℤ^d)` eigenvectors: under the hypotheses of
`generalizedEigenpair_mem_image_complexStrip`, every real eigenvalue `E` with a nonzero
eigenvector `ψ : L2Lattice d` lies in `v '' complexStrip (R / 2)`. -/
theorem eigenvector_mem_image_complexStrip {R κ₁ κ₂ α₀ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hdα₀ : (d : ℝ) < α₀)
    (hW0 : 0 ≤ W_norm) :
    ∃ ε_strip > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} (θ : ℝ) {E : ℝ}
      {ψ : L2Lattice d},
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm α₀ (hoppingOp φ) ≤ ENNReal.ofReal W_norm → ‖ε‖ ≤ ε_strip →
      ψ ≠ 0 → qpHamiltonian v ω φ ε (θ : ℂ) ψ = (E : ℂ) • ψ →
      ∃ θ₀ ∈ complexStrip (R / 2), v θ₀ = (E : ℂ) := by
  obtain ⟨ε_strip, hε_strip, hgen⟩ := generalizedEigenpair_mem_image_complexStrip hv hdα₀ hW0
  refine ⟨ε_strip, hε_strip, ?_⟩
  intro ω φ ε θ E ψ hφ hW hε hψ_ne heig
  exact hgen θ hφ hW hε (isGeneralizedEigenpair_of_eigenvector _ hψ_ne heig)

end EnergyStripBridge

/-! ### 2. Finite-Box Pointwise Decay and Near-Origin Resonance Capture -/

section BoxPointwiseDecay

variable {d : ℕ}

lemma scaleN_strictMono_of_five_lt {τ γ ε₀ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10) :
    StrictMono (scaleN τ γ ε₀) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have h1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ m : ℝ) := Nat.one_le_cast.mpr (scaleN_pos hτ hγ hε₀ hδ0 m)
  have h5 := le_self_pow₀ h1 (by omega : 5 ≠ 0)
  exact_mod_cast (by linarith [hN_grow m] : (scaleN τ γ ε₀ m : ℝ) < (scaleN τ γ ε₀ (m + 1) : ℝ))

/-- Enlarged box `Λtilde ⊇ Λ_{N_s^{29}}` inside `Λ_{2 N_s^{29}}` is `s`-good (`1 ≤ s`) whenever
every resonant center `k ∈ QSet H ω γ ε₀ θ s` has `2 * N_s^{29} < ‖k‖`. -/
theorem exists_good_enlarged_box_of_qSet_disjoint {τ γ ε₀ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    {H : ScaleHierarchy d} {ω : Fin d → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hA : ∀ t ∈ Finset.Icc 1 s, ScalePropA H ω τ γ ε₀ t)
    (hC : ∀ t ∈ Finset.Icc 1 s, ScalePropC H ω γ ε₀ t) {θ : ℝ}
    (hdisj : ∀ k ∈ QSet H ω γ ε₀ θ s, 2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖) :
    ∃ Λtilde : Finset (Fin d → ℤ),
      latticeBoxFinset (scaleN τ γ ε₀ s ^ 29) ⊆ Λtilde ∧
      (∀ y ∈ Λtilde, ‖y‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29) ∧
      IsGoodAtScale H ω γ ε₀ s θ Λtilde := by
  let R_box : ℕ := scaleN τ γ ε₀ s ^ 29
  obtain ⟨Λtilde, hsub, hnear, hclosed⟩ :=
    exists_nested_enlargement hτ hγ hε₀ hδ0 hN_grow s hA θ (latticeBoxFinset R_box)
  have hNs_gt : (500 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow hs
  have hNs_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := by linarith
  have hNs_5_le_29 : (scaleN τ γ ε₀ s : ℝ) ^ 5 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 :=
    pow_le_pow_right₀ hNs_1 (by omega : 5 ≤ 29)
  have hNs_6_le_29 : (scaleN τ γ ε₀ s : ℝ) ^ 6 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 :=
    pow_le_pow_right₀ hNs_1 (by omega : 6 ≤ 29)
  have hy_norm : ∀ y ∈ Λtilde, ‖y‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := hnear y hy
    have hz_norm : ‖z‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      simpa [R_box, Nat.cast_pow] using norm_le_of_mem_latticeBoxFinset hz
    have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
    nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
  refine ⟨Λtilde, hsub, hy_norm, isGoodAtScale_of_disjoint_qSet
    (fun t ht ↦ ⟨hA t ht, hC t ht⟩) hclosed fun k hk hsub_k ↦ ?_⟩
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs, le_rfl⟩
  obtain ⟨y, hy⟩ := omegaTildeBlock_nonempty_of_propAC
    (Or.inr ⟨hA s hs_mem, hC s hs_mem⟩) (hk.elim And.left And.left)
  have hy_in : y ∈ Λtilde := hsub_k hy
  have hy_k : ‖intToReal y - k‖ ≤
      (scaleN τ γ ε₀ s : ℝ) ^ 5 + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 :=
    norm_le_of_mem_btilde_tpl hτ hγ hε₀ hδ0 (hA s hs_mem) (mem_omegaTildeBlock.mp hy)
  have h50_prev : 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5 < (scaleN τ γ ε₀ s : ℝ) / 10 := by
    have hg := hN_grow (s - 1); rwa [show s - 1 + 1 = s by omega] at hg
  have hNs_le_5 : (scaleN τ γ ε₀ s : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 :=
    le_self_pow₀ hNs_1 (by omega : 5 ≠ 0)
  have hk_norm : ‖k‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
    obtain ⟨z, hz, hyz⟩ := hnear y hy_in
    have hz_norm : ‖z‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
      simpa [R_box, Nat.cast_pow] using norm_le_of_mem_latticeBoxFinset hz
    have hy_le : ‖intToReal y‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 + 50 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
      rw [norm_intToReal]
      have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
      linarith
    have htri_k : ‖k‖ ≤ ‖intToReal y‖ + ‖intToReal y - k‖ := by
      have : k = intToReal y - (intToReal y - k) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have hpow6 : (scaleN τ γ ε₀ s : ℝ) ^ 6 =
        (scaleN τ γ ε₀ s : ℝ) * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by ring
    nlinarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
  exact not_lt_of_ge hk_norm (hdisj k hk)

/-- Pointwise Poisson estimate on an enlarged box `Λtilde ⊇ Λ_{N_s^{29}}` (`1 ≤ s`) at any site
`n₀` with `4 * ‖n₀‖ ≤ N_s^{29}` whenever `QSet H ω γ ε₀ θ s` avoids the ball of radius
`2 * N_s^{29}`. -/
theorem box_pointwise_decay_of_resonant_disjoint {R κ₁ κ₂ τ γ α₀ α₁ W_norm ε₀ C_ψ : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hε₀ : 0 < ε₀) (hδ0 : deltaSeq γ ε₀ 0 < γ)
    (hW0 : 0 ≤ W_norm) (hCψ : 0 < C_ψ)
    (hN_grow : ∀ t : ℕ, 50 * (scaleN τ γ ε₀ t : ℝ) ^ 5 < (scaleN τ γ ε₀ (t + 1) : ℝ) / 10)
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ}
    (hε : ‖ε‖ ≤ ε₀) (hε_le_one : ε₀ ≤ 1)
    (hφ : (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {H : ScaleHierarchy d} {θ : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hP : ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t)
    (hdisj : ∀ k ∈ QSet H ω γ ε₀ θ s, 2 * ((scaleN τ γ ε₀ s : ℝ) ^ 29) < ‖k‖)
    {ψ : (Fin d → ℤ) → ℂ}
    (hpoly : ∀ n : Fin d → ℤ, ‖ψ n‖ ≤ C_ψ * (1 + ‖n‖) ^ d)
    (heq : ∀ n : Fin d → ℤ,
      Summable (fun m ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) E) n m * ψ m) ∧
      (∑' m, opEntry (shiftedOp v ω φ ε (θ : ℂ) E) n m * ψ m) = 0)
    {n₀ : Fin d → ℤ} (hn₀ : 4 * ‖n₀‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29) :
    ‖ψ n₀‖ ≤ C_ψ * (2 ^ α₁ + 12 ^ α₁ * 3 ^ d) * W_norm *
      (((scaleN τ γ ε₀ s : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
        ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
  have hα₀_pos : 0 < α₀ := hd_pos.trans hdα₀
  have hα₁_pos : 0 < α₁ := lt_trans (by positivity) hα₁
  have hd_lt_α₁ : (d : ℝ) < α₁ := lt_trans (hdα₀.trans hα₀) (by linarith)
  have hs_mem : s ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hs, le_rfl⟩
  obtain ⟨Λtilde, hbox, hy_norm, hgood⟩ := exists_good_enlarged_box_of_qSet_disjoint
    hτ hγ hε₀ hδ0 hN_grow hs (fun t ht ↦ (hP t ht).propA) (fun t ht ↦ (hP t ht).propC) hdisj
  obtain ⟨hinv, _, hg0_lt, hgα_lt⟩ := (hP s hs_mem).propE.good_set θ Λtilde hgood
  obtain ⟨hsum_hop, htsum_hop⟩ := hopping_tsum_le_of_sobolevNorm hW0 hφ hW
  have hNs_gt : (500 : ℝ) < (scaleN τ γ ε₀ s : ℝ) :=
    scaleN_gt_five_hundred hτ hγ hε₀ hδ0 hN_grow hs
  have hNs_1 : (1 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) := by linarith
  let R_s : ℝ := (scaleN τ γ ε₀ s : ℝ) ^ 29
  have hRs_gt_500 : 500 < R_s := lt_of_lt_of_le hNs_gt (le_self_pow₀ hNs_1 (by omega : 29 ≠ 0))
  have hRs_1 : 1 ≤ R_s := by linarith
  have hRs_pos : 0 < R_s := zero_lt_one.trans_le hRs_1
  have hds_pos : 0 < deltaSeq γ ε₀ s := deltaSeq_pos hγ hε₀ s
  have hds_lt1 : deltaSeq γ ε₀ s < 1 := deltaSeq_lt_one hγ hγ1 hε₀ hδ0 s
  have hn₀_mem : n₀ ∈ Λtilde := hbox <| mem_latticeBoxFinset_of_norm_le <| by
    rw [Nat.cast_pow]; linarith [norm_nonneg n₀]
  have hG0_le : sobolevNorm 0 (greenOp (Λtilde : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
      ENNReal.ofReal
        (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by
    have h1 : (deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15) ≤ (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hds_pos hds_lt1.le (by norm_num)
    have h2 : (1 : ℝ) ≤ ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ :=
      Real.one_le_rpow (one_le_pow₀ hNs_1) hα₁_pos.le
    exact hg0_lt.le.trans <| ENNReal.ofReal_le_ofReal <|
      h1.trans (le_mul_of_one_le_left (Real.rpow_nonneg hds_pos.le _) h2)
  have hzeta_ub : (zetaSeq H s) ^ α₁ ≤ 3 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ := by
    have hgu := block_geom_uniform hd hτ hγ hε₀ hδ0 hN_grow hs (hP s hs_mem).propA
    have hle : zetaSeq H s ≤ 3 * (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
      have h201_z : zetaSeq H s ≤ 201 * (scaleN τ γ ε₀ s : ℝ) ^ 3 := hgu.2.2.2.1
      have hsq : (201 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 2 := by
        calc (201 : ℝ) ≤ 500 ^ 2 := by norm_num
          _ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hNs_gt.le 2
      have h201_le : 201 * (scaleN τ γ ε₀ s : ℝ) ^ 3 ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 := by
        calc 201 * (scaleN τ γ ε₀ s : ℝ) ^ 3
            ≤ (scaleN τ γ ε₀ s : ℝ) ^ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
          _ = (scaleN τ γ ε₀ s : ℝ) ^ 5 := by ring
      linarith [show (0 : ℝ) ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 by positivity]
    exact (Real.rpow_le_rpow (zetaSeq_nonneg H s) hle hα₁_pos.le).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))
  have hGα_le : sobolevNorm α₁ (greenOp (Λtilde : Set (Fin d → ℤ))
      (shiftedOp v ω φ ε (θ : ℂ) E)) ≤
      ENNReal.ofReal (3 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
        (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) :=
    (hgα_lt α₁ ⟨hα₁_pos, le_rfl⟩).le.trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right hzeta_ub (Real.rpow_nonneg hds_pos.le _)
  have hpoi := poisson_two_zone_bound hφ (bddAbove_potential_ofReal hv ω θ)
    (hε.trans hε_le_one) hW0 hd_lt_α₁.le (by linarith) hα₁_pos hsum_hop htsum_hop hn₀_mem hinv
    hCψ.le hpoly heq (by positivity) (by positivity) hG0_le hGα_le
    (fun n' ↦ ‖n'‖ ≤ (1 / 2) * R_s)
    (r_I := (1 / 2) * R_s) (c_I := 2) (r_II := (1 / 4) * R_s) (R_II := 3 * R_s)
    (by positivity) (by norm_num) (by positivity) (by positivity)
    (fun n' _ hn'_le n'' hn'' ↦ by
      have hn''_gt : R_s < ‖n''‖ := by
        by_contra hle; push Not at hle
        exact hn'' (hbox (mem_latticeBoxFinset_of_norm_le (by rw [Nat.cast_pow]; exact hle)))
      have htri : ‖n''‖ ≤ ‖n' - n''‖ + ‖n'‖ := by
        have h := norm_sub_le n' (n' - n'')
        rw [sub_sub_cancel, add_comm] at h; exact h
      exact ⟨by linarith, by linarith⟩)
    (fun n' _ hn'_gt ↦ by
      have hgt : (1 / 2) * R_s < ‖n'‖ := lt_of_not_ge hn'_gt
      have htri : ‖n'‖ ≤ ‖n₀‖ + ‖n₀ - n'‖ := by
        calc ‖n'‖ = ‖n₀ + (n' - n₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖n₀‖ + ‖n' - n₀‖ := norm_add_le _ _
          _ = ‖n₀‖ + ‖n₀ - n'‖ := by rw [norm_sub_rev]
      linarith)
    (fun n' hn' _ ↦ by linarith [hy_norm n' hn'])
  have hr1 : ((1 / 2) * R_s) ^ (-(α₁ - (d : ℝ))) =
      2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hRs_pos.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg, show -(α₁ - (d : ℝ)) = -α₁ + (d : ℝ) by ring]
  have hr2 : ((1 / 4) * R_s) ^ (-α₁) = 4 ^ α₁ * R_s ^ (-α₁) := by
    rw [Real.mul_rpow (by norm_num) hRs_pos.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg]
  have hmul3 : (3 * R_s) ^ (d : ℝ) = 3 ^ d * R_s ^ (d : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hRs_pos.le, Real.rpow_natCast, Real.rpow_natCast]
  have h2_eq : (2 : ℝ) ^ d * (2 : ℝ) ^ (α₁ - (d : ℝ)) = 2 ^ α₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add zero_lt_two]; congr 1; ring
  have h12_eq : (3 : ℝ) ^ α₁ * (4 : ℝ) ^ α₁ = 12 ^ α₁ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have hRs_comb : R_s ^ (-α₁) * R_s ^ (d : ℝ) = R_s ^ (-α₁ + (d : ℝ)) :=
    (Real.rpow_add hRs_pos _ _).symm
  have hRs_d_le : R_s ^ (-α₁ + (d : ℝ)) ≤ R_s ^ (-α₁ + 2 * (d : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hRs_1 (by linarith)
  refine hpoi.trans ?_
  rw [hr1, hr2, hmul3]
  calc C_ψ * 1 * W_norm *
        (((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) * 2 ^ d *
            (2 ^ (α₁ - (d : ℝ)) * R_s ^ (-α₁ + (d : ℝ))) +
          3 ^ α₁ * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) *
            (4 ^ α₁ * R_s ^ (-α₁)) * (3 ^ d * R_s ^ (d : ℝ)))
      = C_ψ * W_norm *
          ((2 ^ d * 2 ^ (α₁ - (d : ℝ))) * R_s ^ (-α₁ + (d : ℝ)) *
            ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3) +
            ((3 ^ α₁ * 4 ^ α₁) * 3 ^ d) * (R_s ^ (-α₁) * R_s ^ (d : ℝ)) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by ring
    _ = C_ψ * (2 ^ α₁ + 12 ^ α₁ * 3 ^ d) * W_norm *
          (R_s ^ (-α₁ + (d : ℝ)) * ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ *
            (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by
        rw [h2_eq, h12_eq, hRs_comb]; ring
    _ ≤ _ := by gcongr

/-- If a polynomially bounded solution `ψ` (`‖ψ n‖ ≤ C_ψ * (1 + ‖n‖)^d`) of `shiftedOp ψ = 0`
has `C_ψ * N_s^{-15 α₁} ≤ ‖ψ n₀‖` at some `n₀` with `4 * ‖n₀‖ ≤ N_s^{29}` (`1 ≤ s`), then
`QSet H ω γ ε₀ θ s` intersects the ball of radius `2 * N_s^{29}`. -/
theorem exists_resonant_near_origin_of_lower_bound {R κ₁ κ₂ τ γ α₀ α₁ W_norm : ℝ}
    {v : ℂ → ℂ} (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) (hd : 1 ≤ d)
    (hdα₀ : (d : ℝ) < α₀) (hα₀ : α₀ < τ) (hα₁ : 2200 * τ < α₁)
    (hγ : 0 < γ) (hW0 : 0 ≤ W_norm) :
    ∃ ε_bound > 0, ∀ {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ} {ε₀ : ℝ},
      IsDiophantine τ γ ω →
      (∑' k : Fin d → ℤ, (‖φ k‖₊ : ℝ≥0∞)) < ⊤ →
      sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm →
      0 < ε₀ → ε₀ ≤ ε_bound → ‖ε‖ ≤ ε₀ →
      ∀ {H : ScaleHierarchy d},
        (∀ t ≥ 1, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ∀ {θ C_ψ : ℝ} {ψ : (Fin d → ℤ) → ℂ}, 0 < C_ψ →
        (∀ n : Fin d → ℤ, ‖ψ n‖ ≤ C_ψ * (1 + ‖n‖) ^ d) →
        (∀ n : Fin d → ℤ,
          Summable (fun m ↦ opEntry (shiftedOp v ω φ ε (θ : ℂ) E) n m * ψ m) ∧
          (∑' m, opEntry (shiftedOp v ω φ ε (θ : ℂ) E) n m * ψ m) = 0) →
        ∀ {s : ℕ}, 1 ≤ s →
        ∀ {n₀ : Fin d → ℤ}, 4 * ‖n₀‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 29 →
        C_ψ * (scaleN τ γ ε₀ s : ℝ) ^ (-15 * α₁) ≤ ‖ψ n₀‖ →
        ∃ k₀ ∈ QSet H ω γ ε₀ θ s, ‖k₀‖ ≤ 2 * (scaleN τ γ ε₀ s : ℝ) ^ 29 := by
  have hτ : 0 < τ := lt_of_le_of_lt (Nat.cast_nonneg d) (hdα₀.trans hα₀)
  have hdτ : (d : ℝ) < τ := hdα₀.trans hα₀
  let C_box : ℝ := (2 ^ α₁ + 12 ^ α₁ * 3 ^ d) * (W_norm + 1)
  have hCbox : 0 < C_box := by positivity
  obtain ⟨ε_geom, hεg, hGeom⟩ := exists_eps_geom_bounds hτ hγ
  obtain ⟨ε_dyn, hεd, hDyn⟩ := dyn_loc_decay_bound (d := d) (C := C_box) hdτ hα₁ hγ hCbox
  refine ⟨min (min ε_geom ε_dyn) 1, by positivity, ?_⟩
  intro ω φ ε E ε₀ hω hφ hW hε₀ hle hε H hP θ C_ψ ψ hCψ hpoly heq s hs n₀ hn₀ hlow
  have hle_g : ε₀ ≤ ε_geom := (hle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hle_d : ε₀ ≤ ε_dyn := (hle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε_le_one : ε₀ ≤ 1 := hle.trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 := (gamma_le_half_of_isDiophantine hd hω).trans (by norm_num)
  obtain ⟨hδ0_min, hN_grow, _⟩ := hGeom ε₀ hε₀ hle_g
  have hδ0 : deltaSeq γ ε₀ 0 < γ := hδ0_min.trans_le (min_le_left _ _)
  have hds_pos : 0 < deltaSeq γ ε₀ s := deltaSeq_pos hγ hε₀ s
  by_contra hno; push Not at hno
  have hbd := box_pointwise_decay_of_resonant_disjoint hv hd hdα₀ hα₀ hα₁ hγ hγ1 hε₀ hδ0 hW0
    hCψ hN_grow hε hε_le_one hφ hW hs (fun t ht ↦ hP t (Finset.mem_Icc.mp ht).1) hno
    hpoly heq hn₀
  have hdyn_s := hDyn ε₀ hε₀ hle_d (s - 1)
  rw [show s - 1 + 1 = s by omega] at hdyn_s
  have hle_box : C_ψ * (2 ^ α₁ + 12 ^ α₁ * 3 ^ d) * W_norm ≤ C_ψ * C_box := by
    dsimp only [C_box]
    rw [mul_assoc C_ψ]
    have hW_le : W_norm ≤ W_norm + 1 := by linarith
    gcongr
  have hlt : ‖ψ n₀‖ < C_ψ * (scaleN τ γ ε₀ s : ℝ) ^ (-15 * α₁) := by
    calc ‖ψ n₀‖ ≤ C_ψ * (2 ^ α₁ + 12 ^ α₁ * 3 ^ d) * W_norm *
            (((scaleN τ γ ε₀ s : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := hbd
      _ ≤ (C_ψ * C_box) *
            (((scaleN τ γ ε₀ s : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
              ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hle_box (by positivity)
      _ = C_ψ * (C_box * ((scaleN τ γ ε₀ s : ℝ) ^ 29) ^ (-α₁ + 2 * (d : ℝ)) *
            ((scaleN τ γ ε₀ s : ℝ) ^ 5) ^ α₁ * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3)) := by ring
      _ < C_ψ * (scaleN τ γ ε₀ s : ℝ) ^ (-15 * α₁) := mul_lt_mul_of_pos_left hdyn_s hCψ
  linarith

end BoxPointwiseDecay

end Papers.arxiv_2408_01913
