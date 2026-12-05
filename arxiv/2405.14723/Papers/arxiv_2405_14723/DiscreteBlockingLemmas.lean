module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.DiscreteBlockingBoxes

/-!
# Discrete Chain Barriers and Blocking Spread Lemmas

Proves the static horizontal-strip barrier (`static_blocking_barrier`), multi-cone additive
blocking (`additive_lemma`), and single-cone dynamic blocking (`successful_blocking_lemma`) for
rescaled discrete blocking configurations (`B = leftwardNbhd`, `R = ballL1 ρ`, `1 ≤ ρ`).

## Main declarations

- `Papers.arxiv_2405_14723.blockingMinScale`
- `Papers.arxiv_2405_14723.static_blocking_barrier`
- `Papers.arxiv_2405_14723.additive_lemma`
- `Papers.arxiv_2405_14723.successful_blocking_lemma`

## Source correspondence

Corresponds to `main.tex` (Section 3.2, lines 751-798, and
Section 4, lines 1052-1054).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

section ChainBarrierAndBlueSpread
/-- Uniform scale threshold `L₀(α, αBar, m, ρ, r)` above which rounding slacks across all layers
`0..ℓ` are absorbed by exponential growth `λ ^ ℓ` in `successful_blocking_lemma`. -/
noncomputable def blockingMinScale (α αBar : ℝ) (m ρ : ℕ) (r : ℝ) : ℝ := max 1
  (max (2 / blockingH α m 0) (max ((r / (ρ : ℝ) + 1) / ((r / (ρ : ℝ)) * (compLambda α m / 2) -
    αBar / 2)) (((r / (ρ : ℝ)) * (5 + 2 * ((ρ : ℝ) - 1)) + 1) *
      max 2 (4 / (compLambda α m - 1) ^ 2) / ((αBar - α) / 2))))
lemma blockingMinScale_def (α αBar : ℝ) (m ρ : ℕ) (r : ℝ) : blockingMinScale α αBar m ρ r = max 1
    (max (2 / blockingH α m 0) (max ((r / (ρ : ℝ) + 1) / ((r / (ρ : ℝ)) * (compLambda α m / 2) -
      αBar / 2)) (((r / (ρ : ℝ)) * (5 + 2 * ((ρ : ℝ) - 1)) + 1) *
        max 2 (4 / (compLambda α m - 1) ^ 2) / ((αBar - α) / 2)))) := rfl
lemma one_le_blockingMinScale (α αBar : ℝ) (m ρ : ℕ) (r : ℝ) :
    1 ≤ blockingMinScale α αBar m ρ r := le_max_left _ _
lemma blockingMinScale_pos (α αBar : ℝ) (m ρ : ℕ) (r : ℝ) :
    0 < blockingMinScale α αBar m ρ r :=
  lt_of_lt_of_le zero_lt_one (one_le_blockingMinScale _ _ _ _ _)
/-- Quadratic lower bound for `(1 + δ) ^ n`. -/
lemma quad_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ + ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := quad_le_one_add_pow hδ n; have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rcases n with _ | k
      · simp
      · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
    have := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
    have : (1 + (n : ℝ) * δ + (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) = 1 +
        ((n + 1 : ℕ) : ℝ) * δ + ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2 +
        (n : ℝ) * ((n : ℝ) - 1) / 2 * δ ^ 3 := by push_cast; ring
    have := mul_nonneg hnn (pow_nonneg hδ 3); rw [pow_succ (1 + δ) n]; linarith
private lemma nat_add_one_le_const_mul_pow {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (n : ℝ) + 1 ≤ max 2 (4 / δ ^ 2) * (1 + δ) ^ n := by
  have h1 := quad_le_one_add_pow hδ.le n; have hpow_pos : 0 < (1 + δ) ^ n := pow_pos (by linarith) n
  have hmax2 : (2 : ℝ) ≤ max 2 (4 / δ ^ 2) := le_max_left _ _
  have hmax4 : 4 / δ ^ 2 ≤ max 2 (4 / δ ^ 2) := le_max_right _ _
  rcases n with _ | _ | k
  · simp only [CharP.cast_eq_zero, zero_add, pow_zero, mul_one]; linarith
  · rw [Nat.cast_one, pow_one]; calc (1 : ℝ) + 1 ≤ 2 * (1 + δ) := by nlinarith
      _ ≤ max 2 (4 / δ ^ 2) * (1 + δ) := by gcongr
  · set m := k + 2; have : (2 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast (by omega : 2 ≤ m))
    have hcalc : (4 / δ ^ 2) * (((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) =
        2 * ((m : ℝ) * ((m : ℝ) - 1)) := by field_simp [hδ.ne']; ring
    have hterm : ((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ m := by
      have : 0 ≤ (m : ℝ) * δ := (by positivity); linarith
    calc (m : ℝ) + 1 ≤ (4 / δ ^ 2) * (((m : ℝ) * ((m : ℝ) - 1) / 2) * δ ^ 2) := by
          rw [hcalc]; nlinarith
      _ ≤ (4 / δ ^ 2) * (1 + δ) ^ m := mul_le_mul_of_nonneg_left hterm (by positivity)
      _ ≤ max 2 (4 / δ ^ 2) * (1 + δ) ^ m := mul_le_mul_of_nonneg_right hmax4 hpow_pos.le
/-- Converts step bound `n ≤ ⌊t / r⌋₊` to `r * n ≤ t`. -/
lemma redChain_len_mul_r_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) {n : ℕ}
    (hlen : n ≤ ⌊t / r⌋₊) : r * (n : ℝ) ≤ t := by
  have := mul_le_mul_of_nonneg_left
    (le_trans (Nat.cast_le.mpr hlen) (Nat.floor_le (div_nonneg ht hr.le))) hr.le
  rwa [mul_div_cancel₀ _ hr.ne'] at this
private lemma ballL1_step_l1_le {ρ : ℕ} {u v : ℤ × ℤ} (h : u - v ∈ ballL1 ρ) :
    |(v.1 : ℝ) - (u.1 : ℝ)| + |(v.2 : ℝ) - (u.2 : ℝ)| ≤ (ρ : ℝ) := by
  have hm := mem_ballL1_abs_iff.mp h; exact_mod_cast (show |v.1 - u.1| + |v.2 - u.2| ≤ (ρ : ℤ) by
    rw [abs_sub_comm v.1 u.1, abs_sub_comm v.2 u.2]; simpa [Prod.fst_sub, Prod.snd_sub] using hm)
private lemma l1_sub_le_sum_ballL1 {ρ : ℕ} {γ : List (ℤ × ℤ)}
    (hch : γ.IsChain (fun u v ↦ u - v ∈ ballL1 ρ)) :
    ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < γ.length),
      |((γ[b]'hb).1 : ℝ) - ((γ[a]'(lt_of_le_of_lt hab hb)).1 : ℝ)| +
        |((γ[b]'hb).2 : ℝ) - ((γ[a]'(lt_of_le_of_lt hab hb)).2 : ℝ)| ≤ ((b - a : ℕ) : ℝ) * (ρ : ℝ)
  | a, 0, hab, hb => by have ha : a = 0 := Nat.le_zero.mp hab; subst ha; simp
  | a, b + 1, hab, hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle := Nat.lt_succ_iff.mp hlt; have hb_lt := Nat.lt_of_succ_lt hb
      have := l1_sub_le_sum_ballL1 hch a b hle hb_lt
      have := ballL1_step_l1_le ((List.isChain_iff_getElem.mp hch) b hb)
      have := abs_sub_le ((γ[b + 1]'hb).1 : ℝ) ((γ[b]'hb_lt).1 : ℝ)
        ((γ[a]'(lt_of_le_of_lt hle hb_lt)).1 : ℝ)
      have := abs_sub_le ((γ[b + 1]'hb).2 : ℝ) ((γ[b]'hb_lt).2 : ℝ)
        ((γ[a]'(lt_of_le_of_lt hle hb_lt)).2 : ℝ)
      rw [show ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 from
        by exact_mod_cast (by omega : b + 1 - a = (b - a) + 1)]; linarith
private def intChainSeg (γ : List (ℤ × ℤ)) (a b : ℕ) : List (ℤ × ℤ) := (γ.drop a).take (b - a + 1)
private lemma intChainSeg_ne_nil {γ : List (ℤ × ℤ)} {a b : ℕ} (hab : a ≤ b) (hb : b < γ.length) :
    intChainSeg γ a b ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, intChainSeg, List.length_take, List.length_drop]; omega
private lemma intChainSeg_head {γ : List (ℤ × ℤ)} {a b : ℕ} (hab : a ≤ b) (hb : b < γ.length) :
    (intChainSeg γ a b).head (intChainSeg_ne_nil hab hb) = γ[a]'(lt_of_le_of_lt hab hb) := by
  rw [List.head_eq_getElem]; simp [intChainSeg]
private lemma intChainSeg_getLast {γ : List (ℤ × ℤ)} {a b : ℕ} (hab : a ≤ b) (hb : b < γ.length) :
    (intChainSeg γ a b).getLast (intChainSeg_ne_nil hab hb) = γ[b]'hb := by
  rw [List.getLast_eq_getElem]; simp only [intChainSeg, List.getElem_take, List.getElem_drop]
  congr 1; rw [List.length_take, List.length_drop]; omega
private lemma intChainSeg_isChain {γ : List (ℤ × ℤ)} {P : ℤ × ℤ → ℤ × ℤ → Prop}
    (hch : γ.IsChain P) {a b : ℕ} (hab : a ≤ b) (hb : b < γ.length) :
    (intChainSeg γ a b).IsChain P := by
  rw [List.isChain_iff_getElem]; intro i hi; have : (intChainSeg γ a b).length = b - a + 1 := by
    rw [intChainSeg, List.length_take, List.length_drop]; omega
  rw [this] at hi; simp only [intChainSeg, List.getElem_take, List.getElem_drop]
  simpa [Nat.add_assoc] using (List.isChain_iff_getElem.mp hch) (a + i) (by omega)
private lemma hvHorizLen_intChainSeg_le_mul {ρ : ℕ} {r : ℝ} (hr : 0 < r) {γ : List (ℤ × ℤ)}
    (hch : γ.IsChain (fun u v ↦ u - v ∈ ballL1 ρ)) {a b : ℕ} (hab : a ≤ b) (hb : b < γ.length) :
    hvHorizLen ((intChainSeg γ a b).map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))) ≤
      ((b - a : ℕ) : ℝ) * (ρ : ℝ) := by
  have hlen : (intChainSeg γ a b).length - 1 ≤ ⌊(((b - a : ℕ) : ℝ) * r) / r⌋₊ := by
    rw [mul_div_cancel_right₀ _ hr.ne', Nat.floor_natCast, intChainSeg, List.length_take,
      List.length_drop]; omega
  have := hvHorizLen_le_div_of_subset_ballL1 (subset_refl _)
    (intChainSeg_isChain hch hab hb) hr (by positivity) hlen
  rwa [mul_div_cancel_right₀ _ hr.ne'] at this
private lemma hvHorizLen_cons_int (u : ℤ × ℤ) {η : List (ℤ × ℤ)} (hη : η ≠ []) :
    hvHorizLen ((u :: η).map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))) = |((η.head hη).1 : ℝ) - (u.1 : ℝ)| +
      hvHorizLen (η.map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))) := by cases η with
  | nil => exact absurd rfl hη
  | cons b t => simp only [List.head_cons, List.map_cons]; exact hvHorizLen_cons_cons _ _ _
private lemma exists_first_ge_snd {γ : List (ℤ × ℤ)} (hγ : γ ≠ []) (yTarget : ℤ)
    (hhead : (γ.head hγ).2 < yTarget) (hend : yTarget ≤ (γ.getLast hγ).2) :
    ∃ i : ℕ, 0 < i ∧ ∃ hi : i < γ.length, yTarget ≤ (γ[i]'hi).2 ∧
      ∀ j : ℕ, ∀ hj : j < i, (γ[j]'(lt_trans hj hi)).2 < yTarget := by
  classical
  have hex : ∃ i : ℕ, ∃ hi : i < γ.length, yTarget ≤ (γ[i]'hi).2 := ⟨γ.length - 1,
    Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hγ) zero_lt_one, by rwa [← List.getLast_eq_getElem]⟩
  let i := Nat.find hex; have hi_spec := Nat.find_spec hex
  have hi_pos : 0 < i := by
    by_contra h0; obtain ⟨_, hge⟩ := (Nat.find_eq_zero hex).mp (Nat.eq_zero_of_not_pos h0)
    rw [← List.head_eq_getElem hγ] at hge; omega
  exact ⟨i, hi_pos, hi_spec.1, hi_spec.2, fun j hj ↦ by_contra fun hnot ↦
    Nat.find_min hex hj ⟨lt_trans hj hi_spec.1, le_of_not_gt hnot⟩⟩
private lemma blockingG_div_sum_blockingH_eq {α : ℝ} (hα : α ≠ 0) (m : ℕ) :
    ∀ ℓ : ℕ, blockingG α m 1 / α + ∑ j ∈ Finset.range (ℓ + 1), blockingH α m j =
      blockingH α m 0 + blockingG α m (ℓ + 1) / α
  | 0 => by rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]; ring
  | ℓ + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, blockingG_div_sum_blockingH_eq hα m ℓ, add_assoc]
    congr 1; have := blockingG_succ_eq α m (ℓ + 1); field_simp [hα]; linarith
private lemma redChain_init_pot {L α : ℝ} {m ρ : ℕ} {c : ℤ × ℤ} {x₀ : ℝ}
    (hL_pos : 0 < L) (hx₀ : |x₀ - (c.1 : ℝ)| ≤ 1)
    {γ₀ : List (ℤ × ℤ)} (hγ₀ : γ₀ ≠ []) (hch₀ : γ₀.IsChain (fun u v ↦ u - v ∈ ballL1 ρ))
    (hhead : (((γ₀.head hγ₀).1 : ℝ), ((γ₀.head hγ₀).2 : ℝ)) ∈
      affineConeDown (x₀ - (c.1 : ℝ)) (-L * blockingG α m 1 / α))
    {i₀ : ℕ} (hi₀_lt : i₀ < γ₀.length) (hi₀_ge : 1 ≤ (γ₀[i₀]'hi₀_lt).2) :
    L * (blockingG α m 1 / α) - 1 + intervalDist ((γ₀[i₀]'hi₀_lt).1 : ℝ)
      (L * blockingS α m 0) (L * (blockingS α m 0 + blockingF α m 0)) ≤ (i₀ : ℝ) * (ρ : ℝ) := by
  have hl1 := l1_sub_le_sum_ballL1 hch₀ 0 i₀ (Nat.zero_le _) hi₀_lt
  simp only [Nat.sub_zero, ← List.head_eq_getElem hγ₀] at hl1
  have : intervalDist ((γ₀[i₀]'hi₀_lt).1 : ℝ) (L * blockingS α m 0)
      (L * (blockingS α m 0 + blockingF α m 0)) ≤ |((γ₀[i₀]'hi₀_lt).1 : ℝ)| := by
    rw [blockingS_zero, blockingF_zero, mul_zero, zero_add, mul_one]
    simpa [sub_zero] using intervalDist_le_abs_sub (x := ((γ₀[i₀]'hi₀_lt).1 : ℝ)) le_rfl hL_pos.le
  have := mem_affineConeDown_iff.mp hhead; have := le_abs_self (((γ₀[i₀]'hi₀_lt).2 : ℝ) -
    ((γ₀.head hγ₀).2 : ℝ)); have := abs_sub_le ((γ₀[i₀]'hi₀_lt).1 : ℝ) ((γ₀.head hγ₀).1 : ℝ) 0
  have := abs_sub_le ((γ₀.head hγ₀).1 : ℝ) (x₀ - (c.1 : ℝ)) 0
  have : (1 : ℝ) ≤ ((γ₀[i₀]'hi₀_lt).2 : ℝ) := (by exact_mod_cast hi₀_ge)
  have : L * (blockingG α m 1 / α) = -(-L * blockingG α m 1 / α) := (by ring)
  simp only [sub_zero] at *; linarith
private lemma redChain_layer_step {L α αBar r : ℝ} {m ρ j : ℕ}
    (hρ : 1 ≤ ρ) (hr : 0 < r) (hα : 0 < α) (hm : 2 / α < (m : ℝ))
    (hL : blockingMinScale α αBar m ρ r ≤ L) (c : ℤ × ℤ) (y : Fin m → ℤ)
    (hy_lo : ∀ k : Fin m, boxYLo L α m j k.1 ≤ y k)
    (hy_hi : ∀ k : Fin m, y k + (ρ : ℤ) - 1 ≤ boxYHi L α m j k.1)
    {γ γ₀ : List (ℤ × ℤ)} (hγ₀_eq : γ₀ = γ.map (· - c))
    (hch₀ : γ₀.IsChain (fun u v ↦ u - v ∈ ballL1 ρ))
    (havoid : ∀ w ∈ γ, ∀ k : Fin m, w ∉ rectBox (c.1 + boxXLo L α m j k.1)
      (c.1 + boxXHi L α m j k.1) (c.2 + y k) (c.2 + y k + (ρ : ℤ) - 1))
    {i₁ i₂ : ℕ} (hi₁_pos : 0 < i₁) (hi₁₂ : i₁ ≤ i₂) (hi₂_lt : i₂ < γ₀.length)
    (hprev : (γ₀[i₁ - 1]'(by omega)).2 < layerBaseY L α m j)
    (hge₁ : layerBaseY L α m j ≤ (γ₀[i₁]'(by omega)).2)
    (hge₂ : layerBaseY L α m (j + 1) ≤ (γ₀[i₂]'hi₂_lt).2) :
    L * blockingH α m j - (4 + 2 * ((ρ : ℝ) - 1)) +
      intervalDist ((γ₀[i₂]'hi₂_lt).1 : ℝ) (L * blockingS α m (j + 1))
        (L * (blockingS α m (j + 1) + blockingF α m (j + 1))) ≤
    intervalDist ((γ₀[i₁]'(by omega)).1 : ℝ) (L * blockingS α m j)
      (L * (blockingS α m j + blockingF α m j)) + ((i₂ - i₁ : ℕ) : ℝ) * (ρ : ℝ) := by
  have hL_pos := lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hm_pos : 0 < m := (by exact_mod_cast (by nlinarith : (0 : ℝ) < m))
  have hlam := one_lt_compLambda hα hm; have hlam_pos := zero_lt_one.trans hlam
  let η := intChainSeg γ₀ i₁ i₂; have hη_ne := intChainSeg_ne_nil hi₁₂ hi₂_lt
  let u₀ := γ₀[i₁ - 1]'(by omega); let η' := u₀ :: η; have hη'_ne : η' ≠ [] := List.cons_ne_nil _ _
  have hη'_ch_b : η'.IsChain (fun u v ↦ u - v ∈ ballL1 ρ) := by
    rw [List.isChain_cons]; refine ⟨fun b hb ↦ ?_, intChainSeg_isChain hch₀ hi₁₂ hi₂_lt⟩
    rw [List.head?_eq_some_head hη_ne, Option.mem_some_iff] at hb
    rw [← hb, intChainSeg_head hi₁₂ hi₂_lt]
    simpa [u₀, show i₁ - 1 + 1 = i₁ by omega] using
      (List.isChain_iff_getElem.mp hch₀) (i₁ - 1) (by omega)
  have hL2 : 2 ≤ L * blockingH α m 0 := (div_le_iff₀ (blockingH_pos hm2 0)).mp
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hHj_ge : L * blockingH α m 0 ≤ L * blockingH α m j := by
    have hnum_pos : 0 < L * (((m : ℝ) * α / 2 - 1) / ((m : ℝ) + 1)) :=
      mul_pos hL_pos (by simpa [blockingH_zero] using blockingH_pos hm2 0)
    rw [blockingH_def, blockingH_def, pow_zero, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hlam.le :
      1 ≤ (compLambda α m) ^ j) hnum_pos.le]
  have hpot := discreteBarrier_potential hm_pos hρ (L := L * blockingS α m j)
    (R := L * (blockingS α m j + blockingF α m j)) (L' := L * blockingS α m (j + 1))
    (R' := L * (blockingS α m (j + 1) + blockingF α m (j + 1))) (hEff := L * blockingH α m j - 2)
    (δ₀ := 1) (δ₁ := 1) (mul_le_mul_of_nonneg_left (by linarith [blockingF_pos hm2 (j + 1)])
      hL_pos.le) (by linarith) (by rw [blockingS_succ]; linarith)
    (by rw [blockingS_add_blockingF_succ]; linarith) zero_le_one zero_le_one
    (a := fun k ↦ (boxXLo L α m j k.1 : ℝ)) (b := fun k ↦ (boxXHi L α m j k.1 : ℝ)) (y := y)
    (by rw [boxXLo_def]; have := blocking_bar_zero_left α m j; simp only [CharP.cast_eq_zero]
        rw [show (0 : ℝ) * blockingG α m j - (0 + 1) * blockingH α m j + blockingS α m j =
          blockingS α m (j + 1) by simpa using this]; exact (rescale_lt_add_one L _).le)
    (by rw [boxXHi_def, boxXLo_def]; have := blocking_bar_last_right α hm_pos j
        have := add_le_add (le_rescale L (((m - 1 : ℕ) : ℝ) * blockingG α m j -
          (((m - 1 : ℕ) : ℝ) + 1) * blockingH α m j + blockingS α m j))
          (le_rescale L (blockingG α m j))
        have hsum : (((m - 1 : ℕ) : ℝ) * blockingG α m j - (((m - 1 : ℕ) : ℝ) + 1) *
            blockingH α m j + blockingS α m j) + blockingG α m j =
            blockingS α m (j + 1) + blockingF α m (j + 1) := by ring_nf at *; linarith
        rw [← mul_add, hsum] at this; push_cast; linarith)
    (fun k hk ↦ by
      rw [boxXHi_def, boxXLo_def, boxXLo_def]
      have := le_rescale L ((k.1 : ℝ) * blockingG α m j - ((k.1 : ℝ) + 1) * blockingH α m j +
        blockingS α m j); have := le_rescale L (blockingG α m j)
      have := rescale_lt_add_one L (((k.1 + 1 : ℕ) : ℝ) * blockingG α m j -
        (((k.1 + 1 : ℕ) : ℝ) + 1) * blockingH α m j + blockingS α m j)
      have := blocking_bar_overlap α m j k.1; dsimp only at *; push_cast at *; linarith)
    (fun k hk ↦ by
      have := hy_hi k; have := hy_lo ⟨k.1 + 1, hk⟩; have := boxYHi_add_one L α m j k.1
      dsimp only at *; omega)
    hη'_ne (isChain_abs_snd_sub_le_of_subset_ballL1 (subset_refl _) hη'_ch_b)
    (by change u₀.2 < y ⟨0, hm_pos⟩; have := layerBaseY_le_boxYLo hL_pos hlam_pos j 0
        have := hy_lo ⟨0, hm_pos⟩; dsimp only [u₀] at *; omega)
    (by rw [show η'.getLast hη'_ne = η.getLast hη_ne from List.getLast_cons hη_ne,
          intChainSeg_getLast hi₁₂ hi₂_lt]; have := hy_hi ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
        have := boxYHi_lt_layerBaseY_succ hL_pos hlam_pos j (Nat.sub_lt hm_pos zero_lt_one)
        have : (1 : ℤ) ≤ (ρ : ℤ) := (by exact_mod_cast hρ); dsimp only at *; omega)
    (fun z hz k ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ↦ by
      have hz₀ : z ∈ γ₀ := by rcases List.mem_cons.mp hz with rfl | hzη
                              · exact List.getElem_mem (by omega)
                              · exact List.mem_of_mem_drop (List.mem_of_mem_take hzη)
      rw [hγ₀_eq, List.mem_map] at hz₀; rcases hz₀ with ⟨w, hwγ, rfl⟩
      simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at hx1 hx2 hy1 hy2
      exact havoid w hwγ k (mem_rectBox_iff.mpr ⟨by exact_mod_cast (by linarith :
          (c.1 : ℝ) + (boxXLo L α m j k.1 : ℝ) ≤ (w.1 : ℝ)), by exact_mod_cast (by linarith :
          (w.1 : ℝ) ≤ (c.1 : ℝ) + (boxXHi L α m j k.1 : ℝ)), by exact_mod_cast (by linarith :
          (c.2 : ℝ) + (y k : ℝ) ≤ (w.2 : ℝ)), by exact_mod_cast (by linarith :
          (w.2 : ℝ) ≤ (c.2 : ℝ) + (y k : ℝ) + (ρ : ℝ) - 1)⟩))
  rw [show η'.head hη'_ne = u₀ from rfl, show η'.getLast hη'_ne = γ₀[i₂]'hi₂_lt from by
    rw [List.getLast_cons hη_ne, intChainSeg_getLast hi₁₂ hi₂_lt], hvHorizLen_cons_int u₀ hη_ne,
    intChainSeg_head hi₁₂ hi₂_lt, max_self, mul_one] at hpot
  have hstep_b1 := ballL1_step_l1_le ((List.isChain_iff_getElem.mp hch₀) (i₁ - 1) (by omega))
  simp only [show i₁ - 1 + 1 = i₁ by omega] at hstep_b1
  have hy_jmp : (1 : ℝ) ≤ |((γ₀[i₁]'(by omega)).2 : ℝ) - (u₀.2 : ℝ)| := le_trans
    (by exact_mod_cast (show (1 : ℤ) ≤ (γ₀[i₁]'(by omega)).2 - u₀.2 by dsimp only [u₀]; omega))
    (le_abs_self _); have hx_jmp : |((u₀.1 : ℝ) - ((γ₀[i₁]'(by omega)).1 : ℝ))| ≤ (ρ : ℝ) - 1 := by
    rw [abs_sub_comm]; linarith
  have := (abs_sub_le_iff.mp (abs_intervalDist_sub_le (u₀.1 : ℝ) ((γ₀[i₁]'(by omega)).1 : ℝ)
    (L * blockingS α m j) (L * (blockingS α m j + blockingF α m j)))).1
  have := hvHorizLen_intChainSeg_le_mul hr hch₀ hi₁₂ hi₂_lt; linarith
private lemma redChain_slack_le {L α αBar r : ℝ} {m ρ : ℕ}
    (hρ : 1 ≤ ρ) (hr : 0 < r) (hα : 0 < α) (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ))
    (hm : 2 / α < (m : ℝ)) (hL : blockingMinScale α αBar m ρ r ≤ L) (ℓ : ℕ) :
    L * (blockingG α m ℓ + actWidth α αBar m ℓ) + 1 ≤
      (r / (ρ : ℝ)) * (L * (blockingG α m 1 / α + ∑ j ∈ Finset.range ℓ, blockingH α m j) -
        1 - (4 + 2 * ((ρ : ℝ) - 1)) * (ℓ : ℝ)) := by
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm; have hlam := one_lt_compLambda hα hm
  have hlam_pos := zero_lt_one.trans hlam; have hρ_pos : (0 : ℝ) < (ρ : ℝ) := (by exact_mod_cast hρ)
  cases ℓ with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, CharP.cast_eq_zero, mul_zero,
      sub_zero, blockingG_zero, actWidth_zero]
    have := (div_le_iff₀ (by nlinarith : 0 < (r / (ρ : ℝ)) * (compLambda α m / 2) - αBar / 2)).mp
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
    rw [show blockingG α m 1 / α = compLambda α m / 2 from by
      rw [blockingG_def, pow_one]; field_simp [hα.ne']]; linarith
  | succ n =>
    rw [blockingG_div_sum_blockingH_eq hα.ne' m n]
    have hnat : (n : ℝ) + 1 ≤ max 2 (4 / (compLambda α m - 1) ^ 2) * (compLambda α m) ^ n := by
      simpa [add_sub_cancel] using nat_add_one_le_const_mul_pow (sub_pos.mpr hlam) n
    have hLn := (div_le_iff₀ (by linarith : 0 < (αBar - α) / 2)).mp (le_trans
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
    have : (1 : ℝ) ≤ (ρ : ℝ) := (by exact_mod_cast hρ); have : (1 : ℝ) ≤ (n : ℝ) + 1 :=
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h1 : 1 + (4 + 2 * ((ρ : ℝ) - 1)) * ((n : ℝ) + 1) ≤ (5 + 2 * ((ρ : ℝ) - 1)) *
        ((n : ℝ) + 1) := (by nlinarith)
    have := mul_le_mul_of_nonneg_left h1 (div_nonneg hr.le hρ_pos.le)
    have hslack : (r / (ρ : ℝ)) * (1 + (4 + 2 * ((ρ : ℝ) - 1)) * ((n : ℝ) + 1)) + 1 ≤
        L * ((αBar - α) / 2) * (compLambda α m) ^ n := calc
      _ ≤ ((r / (ρ : ℝ)) * (5 + 2 * ((ρ : ℝ) - 1)) + 1) * ((n : ℝ) + 1) := by linarith
      _ ≤ (((r / (ρ : ℝ)) * (5 + 2 * ((ρ : ℝ) - 1)) + 1) * max 2 (4 / (compLambda α m - 1) ^ 2)) *
          (compLambda α m) ^ n := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hnat (by positivity)
      _ ≤ (L * ((αBar - α) / 2)) * (compLambda α m) ^ n :=
          mul_le_mul_of_nonneg_right hLn (pow_nonneg hlam_pos.le n)
      _ = _ := by ring
    have : αBar * (blockingG α m (n + 1) / α) = blockingG α m (n + 1) +
        actWidth α αBar m (n + 1) + ((αBar - α) / 2) * (compLambda α m) ^ n := by
      rw [blockingG_succ_eq, actWidth_succ, blockingG_def]; field_simp [hα.ne']; ring
    have hbh0 := (blockingH_pos hm2 0).le; have := mul_nonneg (by linarith : 0 ≤ αBar) hbh0
    have := mul_le_mul_of_nonneg_right hαBar_r.le (add_nonneg hbh0 (div_nonneg
      (blockingG_pos hm2 (n + 1)).le hα.le))
    have := mul_le_mul_of_nonneg_left (by rw [mul_add] at *; linarith : blockingG α m (n + 1) +
        actWidth α αBar m (n + 1) + ((αBar - α) / 2) * (compLambda α m) ^ n ≤
      (r / (ρ : ℝ)) * (blockingH α m 0 + blockingG α m (n + 1) / α))
      ((blockingMinScale_pos α αBar m ρ r).le.trans hL); push_cast; linarith
/-- Traversal time lower bound for red causal chains avoiding layer strips. -/
lemma redChain_time_ge_of_avoids_strips {L α αBar r : ℝ} {m ρ ℓ : ℕ}
    (hρ : 1 ≤ ρ) (hr : 0 < r) (hα : 0 < α) (hαBar : α < αBar)
    (hαBar_r : αBar < r / (ρ : ℝ)) (hm : 2 / α < (m : ℝ))
    (hL : blockingMinScale α αBar m ρ r ≤ L) {c : ℤ × ℤ} {x₀ : ℝ}
    (hx₀ : |x₀ - (c.1 : ℝ)| ≤ 1) (y : ∀ j < ℓ, Fin m → ℤ)
    (hy_lo : ∀ j (hj : j < ℓ) (k : Fin m), boxYLo L α m j k.1 ≤ y j hj k)
    (hy_hi : ∀ j (hj : j < ℓ) (k : Fin m), y j hj k + (ρ : ℤ) - 1 ≤ boxYHi L α m j k.1)
    {γ : List (ℤ × ℤ)} (hγ : γ ≠ []) (hchain : γ.IsChain (fun u v ↦ u - v ∈ ballL1 ρ))
    (hhead : (((γ.head hγ).1 : ℝ), ((γ.head hγ).2 : ℝ)) ∈
        affineConeDown x₀ ((c.2 : ℝ) - L * blockingG α m 1 / α))
    (hend : c.2 + layerBaseY L α m ℓ ≤ (γ.getLast hγ).2)
    (havoid : ∀ z ∈ γ, ∀ j (hj : j < ℓ) (k : Fin m), z ∉ rectBox (c.1 + boxXLo L α m j k.1)
      (c.1 + boxXHi L α m j k.1) (c.2 + y j hj k) (c.2 + y j hj k + (ρ : ℤ) - 1)) :
    L * (blockingG α m ℓ + actWidth α αBar m ℓ) + 1 ≤ r * ((γ.length - 1 : ℕ) : ℝ) := by
  have hL_pos := lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm)
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := (by exact_mod_cast hρ)
  let γ₀ := γ.map (· - c); have hγ₀ : γ₀ ≠ [] := by simpa [γ₀] using hγ
  have hch₀ : γ₀.IsChain (fun u v ↦ u - v ∈ ballL1 ρ) := by
    rw [List.isChain_iff_getElem]; intro i hi
    simp only [γ₀, List.length_map, List.getElem_map] at hi ⊢
    simpa [sub_sub_sub_cancel_right] using (List.isChain_iff_getElem.mp hchain) i hi
  have hhead₀ : (((γ₀.head hγ₀).1 : ℝ), ((γ₀.head hγ₀).2 : ℝ)) ∈
      affineConeDown (x₀ - (c.1 : ℝ)) (-L * blockingG α m 1 / α) := by
    rw [show γ₀.head hγ₀ = γ.head hγ - c by simp [γ₀, List.head_map], mem_affineConeDown_iff]
    have hc := mem_affineConeDown_iff.mp hhead; simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    rw [show -L * blockingG α m 1 / α = -(L * blockingG α m 1 / α) by ring]; rw [show (c.2 : ℝ) -
      L * blockingG α m 1 / α = (c.2 : ℝ) - (L * blockingG α m 1 / α) by ring] at hc
    rw [show ((γ.head hγ).1 : ℝ) - (c.1 : ℝ) - (x₀ - (c.1 : ℝ)) = ((γ.head hγ).1 : ℝ) - x₀ from
      by ring]; linarith
  have hend₀ : layerBaseY L α m ℓ ≤ (γ₀.getLast hγ₀).2 := by
    rw [show γ₀.getLast hγ₀ = γ.getLast hγ - c by simp [γ₀, List.getLast_map]]
    simp only [Prod.snd_sub]; omega
  have hfind : ∀ j ≤ ℓ, ∃ i : ℕ, 0 < i ∧ ∃ hi : i < γ₀.length, layerBaseY L α m j ≤ (γ₀[i]'hi).2 ∧
      ∀ t : ℕ, ∀ ht : t < i, (γ₀[t]'(lt_trans ht hi)).2 < layerBaseY L α m j := fun j hj ↦ by
    refine exists_first_ge_snd hγ₀ (layerBaseY L α m j) ?_
      (le_trans (layerBaseY_le_of_le hL_pos hlam_pos hj) hend₀)
    have hc := mem_affineConeDown_iff.mp hhead₀; have := div_pos (mul_pos hL_pos
      (blockingG_pos hm2 1)) hα; have : (1 : ℝ) ≤ (layerBaseY L α m j : ℝ) :=
      (by exact_mod_cast one_le_layerBaseY hL_pos hlam_pos j)
    rw [show -L * blockingG α m 1 / α = -(L * blockingG α m 1 / α) by ring] at hc
    exact_mod_cast (by linarith [abs_nonneg (((γ₀.head hγ₀).1 : ℝ) - (x₀ - (c.1 : ℝ)))] :
      ((γ₀.head hγ₀).2 : ℝ) < (layerBaseY L α m j : ℝ))
  choose idx hidx_pos hidx_lt hidx_ge hidx_min using hfind
  have hidx_mono : ∀ j₁ j₂ (hj₁ : j₁ ≤ ℓ) (hj₂ : j₂ ≤ ℓ), j₁ ≤ j₂ → idx j₁ hj₁ ≤ idx j₂ hj₂ := by
    intro j₁ j₂ hj₁ hj₂ h12; by_contra hgt
    have := hidx_min j₁ hj₁ (idx j₂ hj₂) (lt_of_not_ge hgt); have := hidx_ge j₂ hj₂
    have := layerBaseY_le_of_le hL_pos hlam_pos h12; omega
  have htele : ∀ n (hn : n ≤ ℓ), L * (blockingG α m 1 / α + ∑ j ∈ Finset.range n, blockingH α m j)
      - 1 - (4 + 2 * ((ρ : ℝ) - 1)) * (n : ℝ) + intervalDist ((γ₀[idx n hn]'(hidx_lt n hn)).1 : ℝ)
        (L * blockingS α m n) (L * (blockingS α m n + blockingF α m n)) ≤
      ((idx n hn : ℕ) : ℝ) * (ρ : ℝ) := fun n ↦ by
    induction n with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, add_zero, CharP.cast_eq_zero,
        mul_zero, sub_zero]
      exact redChain_init_pot hL_pos hx₀ hγ₀ hch₀ hhead₀ (hidx_lt 0 (Nat.zero_le ℓ))
        (by simpa [layerBaseY_zero] using hidx_ge 0 (Nat.zero_le ℓ))
    | succ n ih =>
      intro hn; have hn' := Nat.le_of_succ_le hn; have hp := hidx_pos n hn'
      have hm_idx := hidx_mono n (n + 1) hn' hn (Nat.le_succ n)
      have hs := redChain_layer_step hρ hr hα hm hL c (y n hn) (hy_lo n hn) (hy_hi n hn) rfl
        hch₀ (fun w hw k ↦ havoid w hw n hn k) hp hm_idx (hidx_lt (n + 1) hn)
        (hidx_min n hn' (idx n hn' - 1) (by omega)) (hidx_ge n hn') (hidx_ge (n + 1) hn)
      have := ih hn'; rw [Nat.cast_sub hm_idx] at hs
      rw [Finset.sum_range_succ]; push_cast; linarith
  have hfinal := htele ℓ le_rfl; have := intervalDist_nonneg ((γ₀[idx ℓ le_rfl]'(hidx_lt ℓ
    le_rfl)).1 : ℝ) (L * blockingS α m ℓ) (L * (blockingS α m ℓ + blockingF α m ℓ))
  have hlen_eq : γ₀.length = γ.length := List.length_map _
  have hidx_len : ((idx ℓ le_rfl : ℕ) : ℝ) ≤ ((γ.length - 1 : ℕ) : ℝ) := (by exact_mod_cast
    (by have := hidx_lt ℓ le_rfl; rw [hlen_eq] at this; omega : idx ℓ le_rfl ≤ γ.length - 1))
  have hlen_ge : L * (blockingG α m 1 / α + ∑ j ∈ Finset.range ℓ, blockingH α m j) - 1 -
      (4 + 2 * ((ρ : ℝ) - 1)) * (ℓ : ℝ) ≤ ((γ.length - 1 : ℕ) : ℝ) * (ρ : ℝ) := by
    have := mul_le_mul_of_nonneg_right hidx_len hρ_pos.le; linarith
  have hr_ge := mul_le_mul_of_nonneg_left hlen_ge (div_nonneg hr.le hρ_pos.le)
  rw [show (r / (ρ : ℝ)) * (((γ.length - 1 : ℕ) : ℝ) * (ρ : ℝ)) = r * ((γ.length - 1 : ℕ) : ℝ)
    from by field_simp [hρ_pos.ne']] at hr_ge
  exact le_trans (redChain_slack_le hρ hr hα hαBar hαBar_r hm hL ℓ) hr_ge
private lemma blue_strip_of_no_red_before {R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {xLo xBoxHi xAct xActHi y : ℤ}
    (hxLo : xLo ≤ xAct) (hxHi : xBoxHi ≤ xAct) (hxAct : xAct ≤ xActHi) (hblue : ω (xAct, y) = .blue)
    (hnoRed : ∀ x' : ℤ, xLo ≤ x' → x' ≤ xAct → ∀ d : ℕ, d ≤ (xAct - xLo).toNat →
      stateAt leftwardNbhd R r ω coin (d : ℝ) (x', y) ≠ .red) :
    ∀ x ∈ Finset.Icc xLo xBoxHi,
      stateAt leftwardNbhd R r ω coin ((xActHi - xLo : ℤ) : ℝ) (x, y) = .blue := by
  have hstep : ∀ d : ℕ, d ≤ (xAct - xLo).toNat →
      stateAt leftwardNbhd R r ω coin (d : ℝ) (xAct - (d : ℤ), y) = .blue := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hblue
    | succ d ih =>
      intro hd; have hprev := ih (Nat.le_of_succ_le hd); let x' := xAct - ((d + 1 : ℕ) : ℤ)
      have hne_emp := stateAt_ne_empty_of_blue_step (B := leftwardNbhd) (R := R) hr (n := d + 1)
        (Nat.succ_pos d) (by exact_mod_cast Nat.lt_succ_self d : (d : ℝ) < ((d + 1 : ℕ) : ℝ))
        le_rfl (mem_leftwardNbhd_iff.mpr rfl) (by
          have heq : (x', y) + unitE1 = (xAct - (d : ℤ), y) := by
            rw [unitE1_def, Prod.mk_add_mk]; exact Prod.ext (by dsimp only; omega) (by simp)
          rwa [heq]); have hne_red := hnoRed x' (by omega) (by omega) (d + 1) hd
      cases hval : stateAt leftwardNbhd R r ω coin ((d + 1 : ℕ) : ℝ) (x', y) <;>
        first | rfl | exact absurd hval hne_emp | exact absurd hval hne_red
  intro x hx; rw [Finset.mem_Icc] at hx; let d := (xAct - x).toNat
  have hbd := hstep d (by omega); rw [show xAct - (d : ℤ) = x by omega] at hbd
  have htime : (d : ℝ) ≤ ((xActHi - xLo : ℤ) : ℝ) :=
    (by exact_mod_cast (by omega : (d : ℤ) ≤ xActHi - xLo))
  rw [stateAt_mono_time hr htime (by rw [hbd]; decide), hbd]
/-- Blue crosses every successful box horizontally by `boxSpanTime` if unblocked by red. -/
lemma blue_strip_of_no_red_box (R : Finset (ℤ × ℤ)) {r L α αBar : ℝ} {m j i : ℕ}
    (hr : 0 < r) (hL_pos : 0 < L) (hm2 : 2 < α * (m : ℝ)) {cx y₀ : ℤ} (ρ : ℕ)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool) (hact : ∀ y : ℤ, y₀ ≤ y →
      y ≤ y₀ + (ρ : ℤ) - 1 → ∃ x : ℤ, cx + actXLo L α m j i ≤ x ∧
        x ≤ cx + actXHi L α αBar m j i ∧ ω (x, y) = .blue)
    (hnoRed : ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 → ∀ x' : ℤ, cx + boxXLo L α m j i ≤ x' →
      x' ≤ cx + actXHi L α αBar m j i → ∀ d : ℕ, (d : ℝ) ≤ boxSpanTime L α αBar m j →
        stateAt leftwardNbhd R r ω coin (d : ℝ) (x', y) ≠ .red) :
    ∀ z ∈ rectBox (cx + boxXLo L α m j i) (cx + boxXHi L α m j i) y₀ (y₀ + (ρ : ℤ) - 1),
      stateAt leftwardNbhd R r ω coin (boxSpanTime L α αBar m j) z = .blue := by
  intro z hz; rw [mem_rectBox_iff] at hz
  obtain ⟨xAct, hx1, hx2, hblue⟩ := hact z.2 hz.2.2.1 hz.2.2.2
  have htime_eq : ((cx + actXHi L α αBar m j i - (cx + boxXLo L α m j i) : ℤ) : ℝ) =
      boxSpanTime L α αBar m j := by
    rw [show cx + actXHi L α αBar m j i - (cx + boxXLo L α m j i) =
      actXHi L α αBar m j i - boxXLo L α m j i by ring]; exact actXHi_sub_boxXLo_eq L α αBar m j i
  have hsp := blue_strip_of_no_red_before hr (xLo := cx + boxXLo L α m j i)
    (xBoxHi := cx + boxXHi L α m j i) (xAct := xAct) (xActHi := cx + actXHi L α αBar m j i)
    (y := z.2) (by rw [actXLo_def] at hx1; have := boxXLo_le_boxXHi hL_pos hm2 j i; omega)
    (by rw [actXLo_def] at hx1; omega) hx2 hblue (fun x' hx'1 hx'2 d hd ↦ hnoRed z.2 hz.2.2.1
      hz.2.2.2 x' hx'1 (by omega) d (by rw [← htime_eq]; exact_mod_cast
        (by omega : (d : ℤ) ≤ cx + actXHi L α αBar m j i - (cx + boxXLo L α m j i))))
    z.1 (Finset.mem_Icc.mpr ⟨hz.1, hz.2.1⟩); rw [htime_eq] at hsp; simpa using hsp
private lemma not_mem_cone_of_ge_baseY {L α : ℝ} {m j : ℕ} (hL_pos : 0 < L) (hα : 0 < α)
    (hm2 : 2 < α * (m : ℝ)) (hlam_pos : 0 < compLambda α m) {x₀ : ℝ} {z : ℤ × ℤ}
    (hz : layerBaseY L α m j ≤ z.2)
    (hcone : ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeDown x₀ (-L * blockingG α m 1 / α)) : False := by
  have := mem_affineConeDown_iff.mp hcone; have : (1 : ℝ) ≤ (z.2 : ℝ) :=
    (by exact_mod_cast le_trans (one_le_layerBaseY hL_pos hlam_pos j) hz)
  have := div_pos (mul_pos hL_pos (blockingG_pos hm2 1)) hα
  rw [show -L * blockingG α m 1 / α = -(L * blockingG α m 1 / α) by ring] at *
  linarith [abs_nonneg ((z.1 : ℝ) - x₀)]
/-- Static blue strips barrier bound (`main.tex` line 752): for any `B` (e.g. `B = ∅`), static
`ρ`-row blue strips spanning every box `(j, k)` in layers `j < ℓ` prevent red starting in
`affineConeDown 0 (-L * blockingG α m 1 / α)` from reaching `layerBaseY L α m ℓ` before time
`L * (blockingG α m ℓ + actWidth α αBar m ℓ) + 1`. -/
theorem static_blocking_barrier (B : Finset (ℤ × ℤ)) {ρ m : ℕ} (hρ : 1 ≤ ρ) {r α αBar L : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ))
    (hm : 2 / α < (m : ℝ)) (hL : blockingMinScale α αBar m ρ r ≤ L) (ℓ : ℕ)
    (y : ∀ j < ℓ, Fin m → ℤ) (hy_lo : ∀ j (hj : j < ℓ) (k : Fin m), boxYLo L α m j k.1 ≤ y j hj k)
    (hy_hi : ∀ j (hj : j < ℓ) (k : Fin m), y j hj k + (ρ : ℤ) - 1 ≤ boxYHi L α m j k.1)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool) (hred : ∀ z : ℤ × ℤ, ω z = .red →
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeDown 0 (-L * blockingG α m 1 / α))
    (hstrips : ∀ j (hj : j < ℓ) (k : Fin m), ∀ z ∈ rectBox (boxXLo L α m j k.1)
      (boxXHi L α m j k.1) (y j hj k) (y j hj k + (ρ : ℤ) - 1), ω z = .blue) {t : ℝ}
    (ht : t < L * (blockingG α m ℓ + actWidth α αBar m ℓ) + 1) {z : ℤ × ℤ}
    (hz : layerBaseY L α m ℓ ≤ z.2) : stateAt B (ballL1 ρ) r ω coin t z ≠ .red := by
  intro hstate; have hL_pos := lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm)
  by_cases ht0 : t ≤ 0
  · rw [stateAt_of_nonpos B (ballL1 ρ) hr _ _ ht0] at hstate
    exact not_mem_cone_of_ge_baseY hL_pos hα hm2 hlam_pos hz (hred z hstate)
  have ht_nn : 0 ≤ t := (lt_of_not_ge ht0).le
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _, _, _, _, _, ⟨_, hnb⟩⟩ :=
    exists_red_chain_of_stateAt_eq_red hr ht_nn hstate
  have hge := redChain_time_ge_of_avoids_strips (c := (0, 0)) (x₀ := 0) hρ hr hα hαBar hαBar_r
    hm hL (by simp) y hy_lo hy_hi hγ hch (by
      have := hred _ hhead; rw [mem_affineConeDown_iff] at this ⊢
      rwa [show ((((0 : ℤ), (0 : ℤ)).2 : ℤ) : ℝ) - L * blockingG α m 1 / α =
        -L * blockingG α m 1 / α by push_cast; ring])
    (by simpa [hlast] using hz) fun w hw j hj k hwbox ↦ by
      have := hnb w hw 0; rw [stateAt_zero, hstrips j hj k w (by simpa using hwbox)] at this
      exact this rfl
  linarith [redChain_len_mul_r_le hr ht_nn hlen]
/-- Multi-cone additive blocking lemma (`main.tex` `\label{additive_lemma}`, line 788):
a finite family of successful blocking configurations at `(rescale L (x k), 0)` keeps all their
spanning blue strips free of red interference when red starts in the union of downward cones
`affineConeDown (L * x k) (-L * blockingG α m 1 / α)`. -/
theorem additive_lemma {ρ m K : ℕ} (hρ : 1 ≤ ρ) {r α αBar L : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ)) (hm : 2 / α < (m : ℝ))
    (hL : blockingMinScale α αBar m ρ r ≤ L) (maxLayer : ℕ) (x : Fin K → ℝ)
    {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool) (hsuc : ∀ k : Fin K,
      IsSuccessfulBlockingUpTo L α αBar m ρ maxLayer (rescale L (x k), 0) ω)
    (hred : ∀ z : ℤ × ℤ, ω z = .red → ∃ k : Fin K, ((z.1 : ℝ), (z.2 : ℝ)) ∈
      affineConeDown (L * x k) (-L * blockingG α m 1 / α)) : ∀ j ≤ maxLayer,
      (∀ t < L * (blockingG α m j + actWidth α αBar m j) + 1, ∀ z : ℤ × ℤ,
        layerBaseY L α m j ≤ z.2 → stateAt leftwardNbhd (ballL1 ρ) r ω coin t z ≠ .red) ∧
      (∀ k : Fin K, ∀ i : Fin m, ∃ y₀ : ℤ, boxYLo L α m j i.1 ≤ y₀ ∧
        y₀ + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 ∧ ∀ z ∈ rectBox (rescale L (x k) + boxXLo L α m j i.1)
          (rescale L (x k) + boxXHi L α m j i.1) y₀ (y₀ + (ρ : ℤ) - 1),
          stateAt leftwardNbhd (ballL1 ρ) r ω coin (boxSpanTime L α αBar m j) z = .blue) := by
  have hL_pos := lt_of_lt_of_le (blockingMinScale_pos α αBar m ρ r) hL
  have hm2 : 2 < α * (m : ℝ) := (div_lt_iff₀' hα).mp hm
  have hlam_pos := zero_lt_one.trans (one_lt_compLambda hα hm)
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hno_red : ∀ t < L * (blockingG α m j + actWidth α αBar m j) + 1, ∀ z : ℤ × ℤ,
        layerBaseY L α m j ≤ z.2 → stateAt leftwardNbhd (ballL1 ρ) r ω coin t z ≠ .red := by
      intro t ht z hz hstate; by_cases ht0 : t ≤ 0
      · rw [stateAt_of_nonpos leftwardNbhd (ballL1 ρ) hr _ _ ht0] at hstate
        rcases hred z hstate with ⟨k₀, hk₀⟩
        exact not_mem_cone_of_ge_baseY hL_pos hα hm2 hlam_pos hz hk₀
      have ht_nn : 0 ≤ t := (lt_of_not_ge ht0).le
      obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _, _, _, _, _, ⟨_, hnb⟩⟩ :=
        exists_red_chain_of_stateAt_eq_red hr ht_nn hstate
      obtain ⟨k₀, hk₀⟩ := hred (γ.head hγ) hhead
      choose y hyl hyh hyb using
        fun j' (hj' : j' < j) (i : Fin m) ↦ (ih j' hj' (le_trans (Nat.le_of_lt hj') hj)).2 k₀ i
      have hge := redChain_time_ge_of_avoids_strips (c := (rescale L (x k₀), 0))
        (x₀ := L * x k₀) hρ hr hα hαBar hαBar_r hm hL (abs_sub_rescale_lt_one L (x k₀)).le
        y hyl hyh hγ hch (by
          rw [mem_affineConeDown_iff] at hk₀ ⊢
          rwa [show (((rescale L (x k₀), (0 : ℤ)).2 : ℤ) : ℝ) - L * blockingG α m 1 / α =
            -L * blockingG α m 1 / α by push_cast; ring])
        (by simpa [hlast] using hz) fun w hw j' hj' i hwbox ↦ by
          have := hnb w hw (boxSpanTime L α αBar m j')
          rw [hyb j' hj' i w (by simpa using hwbox)] at this; exact this rfl
      linarith [redChain_len_mul_r_le hr ht_nn hlen]
    refine ⟨hno_red, fun k i ↦ ?_⟩
    obtain ⟨y₀, hy1, hy2, hact⟩ := hsuc k j hj i.1 i.2; simp only [zero_add] at hy1 hy2
    refine ⟨y₀, hy1, hy2, blue_strip_of_no_red_box (ballL1 ρ) hr hL_pos hm2 ρ coin hact ?_⟩
    intro y hy_lo _ x' _ _ d hd
    exact hno_red (d : ℝ) (lt_of_le_of_lt hd (boxSpanTime_lt L α αBar m j)) (x', y)
      (le_trans (layerBaseY_le_boxYLo hL_pos hlam_pos j i.1) (le_trans hy1 hy_lo))
/-- Dynamic blocking lemma (`main.tex` `\label{successful_blocking_lemma}`, line 752): for a
successful blocking configuration centered at `(0, 0)` with red initially confined to
`affineConeDown 0 (-L * blockingG α m 1 / α)`, every box in layers `0..ℓ` contains a `ρ`-row
horizontal strip spanning the box that turns `.blue` by time `boxSpanTime L α αBar m j`, strictly
before red can enter layer `j` (or reach any site at height `≥ layerBaseY L α m j`). -/
theorem successful_blocking_lemma {ρ m : ℕ} (hρ : 1 ≤ ρ) {r α αBar L : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hαBar : α < αBar) (hαBar_r : αBar < r / (ρ : ℝ)) (hm : 2 / α < (m : ℝ))
    (hL : blockingMinScale α αBar m ρ r ≤ L) (ℓ : ℕ) {ω : ℤ × ℤ → SiteColor} (coin : ℤ × ℤ → Bool)
    (hsuc : IsSuccessfulBlockingUpTo L α αBar m ρ ℓ (0, 0) ω) (hred : ∀ z : ℤ × ℤ, ω z = .red →
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeDown 0 (-L * blockingG α m 1 / α)) : ∀ j ≤ ℓ,
      (∀ t < L * (blockingG α m j + actWidth α αBar m j) + 1, ∀ z : ℤ × ℤ,
        layerBaseY L α m j ≤ z.2 → stateAt leftwardNbhd (ballL1 ρ) r ω coin t z ≠ .red) ∧
      (∀ i : Fin m, ∃ y₀ : ℤ, boxYLo L α m j i.1 ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ boxYHi L α m j i.1 ∧
        ∀ z ∈ rectBox (boxXLo L α m j i.1) (boxXHi L α m j i.1) y₀ (y₀ + (ρ : ℤ) - 1),
          stateAt leftwardNbhd (ballL1 ρ) r ω coin (boxSpanTime L α αBar m j) z = .blue) := by
  have had := additive_lemma hρ hr hα hαBar hαBar_r hm hL ℓ (K := 1) (fun _ ↦ 0) coin
    (fun _ ↦ by simpa using hsuc) (fun z hz ↦ ⟨0, by simpa using hred z hz⟩)
  intro j hj; obtain ⟨h1, h2⟩ := had j hj; refine ⟨h1, fun i ↦ ?_⟩
  obtain ⟨y₀, hy1, hy2, hblue⟩ := h2 0 i
  exact ⟨y₀, hy1, hy2, fun z hz ↦ hblue z (by simpa using hz)⟩
end ChainBarrierAndBlueSpread

end Papers.arxiv_2405_14723
