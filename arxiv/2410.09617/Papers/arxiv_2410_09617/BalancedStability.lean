module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, Hilal Hama Karim, Gaurav
   Kucheriya, "On Turán-Type Problems and the Abstract Chromatic Number", arXiv:2410.09617v1,
   https://arxiv.org/abs/2410.09617v1, DOI: https://doi.org/10.37236/13541. Original paper
   copyright (c) 2024 Dániel Gerbner, Hilal Hama Karim, Gaurav Kucheriya, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09617.BalancedParameters

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

/-!
# Balancing Dichotomy and Unconditional Stability Transfer for Balanced Parameters

Formalization of Claim 4.4 (`\label{ght}`) and the resulting unconditional weak `k`-ESS-stability
transfer for balanced graph parameters on arbitrary suitable partitions from Section 4 of Dániel
Gerbner, Hilal Hama Karim, and Gaurav Kucheriya, *On Turán-type problems and the abstract chromatic
number* (`main.tex`, lines 327–341), proved under standard Lean
axioms.

## Main declarations

- **Claim 4.4 (`Papers.«arxiv-2410.09617»`)**:
  `GraphParameter.IsBalancedForWithExp.exists_minPart_or_improve`,
  `GraphParameter.IsBalancedForWithExp.eventually_realMinPart_of_editDist_littleO`.
- **Unconditional weak `k`-ESS-stability transfer**:
  `GraphParameter.IsBalancedForNonneg.isWeaklyESSStableWrt_of_isSuitable`.

## Source correspondence

Corresponds to `main.tex` (in `Papers.«arxiv-2410.09617»`):
- Lines 331–341 (`Claim 4.4` `\label{ght}`):
  `GraphParameter.IsBalancedForWithExp.exists_minPart_or_improve`,
  `GraphParameter.IsBalancedForWithExp.eventually_realMinPart_of_editDist_littleO`,
  `GraphParameter.IsBalancedForNonneg.isWeaklyESSStableWrt_of_isSuitable`.
-/

public section

namespace Papers.arxiv_2410_09617

open Filter Asymptotics Finset SimpleGraph

section BalancedStability

private lemma exists_abs_le_rpow_add_two {h : GraphParameter} {k : ℕ} {a : ℝ}
    (hBal : h.IsBalancedForWithExp k a) (ha : 0 ≤ a) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      |h G| ≤ C₀ * (n : ℝ) ^ (a + 2) := by
  obtain ⟨C₁, hC₁, hLip⟩ := exists_lipschitz_editDist_of_isBalancedForWithExp hBal
  obtain ⟨C₂, hC₂, hb_ev⟩ := (GraphParameter.isBalancedForWithExp_def h k a).mp hBal |>.2.2.1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hLip; obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hb_ev
  let N₀ : ℕ := max 1 (max N₁ N₂)
  have hbot : ∀ n ≥ N₀, |h (⊥ : SimpleGraph (Fin n))| ≤
      |h (⊥ : SimpleGraph (Fin N₀))| + (n : ℝ) * C₂ * (n : ℝ) ^ (a + 1) := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base =>
      have := Real.rpow_nonneg (Nat.cast_nonneg N₀) (a + 1)
      exact le_add_of_nonneg_right (by positivity)
    | succ m hm ih =>
    let v₀ : Fin m := ⟨0, (le_max_left 1 _).trans hm⟩
    let iso : cloneVertex (⊥ : SimpleGraph (Fin m)) v₀ ≃g (⊥ : SimpleGraph (Fin (m + 1))) :=
      ⟨(finSuccEquiv m).symm, by simp⟩
    have hst : |h (⊥ : SimpleGraph (Fin (m + 1))) - h (⊥ : SimpleGraph (Fin m))| ≤
        C₂ * (m : ℝ) ^ (a + 1) := by
      rw [← h.apply_congr iso]
      exact hN₂ m (((le_max_right _ _).trans (le_max_right _ _)).trans hm) ⊥ v₀
    have hrpow : (m : ℝ) ^ (a + 1) ≤ ((m + 1 : ℕ) : ℝ) ^ (a + 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ m)) (by linarith)
    have htri : |h (⊥ : SimpleGraph (Fin (m + 1)))| ≤ |h (⊥ : SimpleGraph (Fin m))| +
        |h (⊥ : SimpleGraph (Fin (m + 1))) - h (⊥ : SimpleGraph (Fin m))| := by
      simpa [add_sub_cancel] using abs_add_le (h (⊥ : SimpleGraph (Fin m)))
        (h (⊥ : SimpleGraph (Fin (m + 1))) - h (⊥ : SimpleGraph (Fin m)))
    have h1 := mul_le_mul_of_nonneg_left hrpow (mul_nonneg (Nat.cast_nonneg m) hC₂.le)
    have h2 := mul_le_mul_of_nonneg_left hrpow hC₂.le
    have heq : ((m + 1 : ℕ) : ℝ) * C₂ * ((m + 1 : ℕ) : ℝ) ^ (a + 1) =
        (m : ℝ) * C₂ * ((m + 1 : ℕ) : ℝ) ^ (a + 1) + C₂ * ((m + 1 : ℕ) : ℝ) ^ (a + 1) := by
      push_cast; ring
    linarith
  let C₀ : ℝ := |h (⊥ : SimpleGraph (Fin N₀))| + C₂ + C₁ + 1
  refine ⟨C₀, by have := abs_nonneg (h (⊥ : SimpleGraph (Fin N₀))); positivity,
    eventually_atTop.mpr ⟨N₀, fun n hn G ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 _).trans hn)
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (a + 2) := by
    simpa using Real.rpow_le_rpow zero_le_one
      (by exact_mod_cast (le_max_left 1 _).trans hn) (by linarith : (0 : ℝ) ≤ a + 2)
  have hs1 : (n : ℝ) * C₂ * (n : ℝ) ^ (a + 1) = C₂ * (n : ℝ) ^ (a + 2) := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.rpow_add hn_pos (a + 1) 1, Real.rpow_one]; ring
  have hs2 : C₁ * (n : ℝ) ^ 2 * (n : ℝ) ^ a = C₁ * (n : ℝ) ^ (a + 2) := by
    rw [Real.rpow_add hn_pos a 2, Real.rpow_two]; ring
  have hed : (editDist G (⊥ : SimpleGraph (Fin n)) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have := editDist_le_sq G (⊥ : SimpleGraph (Fin n)); rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hG_sub : |h G - h (⊥ : SimpleGraph (Fin n))| ≤ C₁ * (n : ℝ) ^ (a + 2) :=
    (hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) G ⊥).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hed hC₁.le)
        (Real.rpow_nonneg hn_pos.le a)).trans_eq hs2)
  have htri : |h G| ≤ |h (⊥ : SimpleGraph (Fin n))| + |h G - h (⊥ : SimpleGraph (Fin n))| := by
    simpa [add_sub_cancel] using abs_add_le (h (⊥ : SimpleGraph (Fin n)))
      (h G - h (⊥ : SimpleGraph (Fin n)))
  have hm0 : |h (⊥ : SimpleGraph (Fin N₀))| ≤ |h (⊥ : SimpleGraph (Fin N₀))| * (n : ℝ) ^ (a + 2) :=
    by simpa using mul_le_mul_of_nonneg_left hrpow_ge1 (abs_nonneg _)
  have := hbot n hn; have := Real.rpow_nonneg hn_pos.le (a + 2); dsimp [C₀]; linarith

private lemma exists_sorted_coloring_of_parts {n ℓ : ℕ} {T : SimpleGraph (Fin n)}
    (hT : IsCompleteMultipartiteWithParts ℓ T) :
    ∃ f : Fin n → Fin ℓ, T = (⊤ : SimpleGraph (Fin ℓ)).comap f ∧
      Monotone (fun i : Fin ℓ ↦ #(univ.filter (fun v ↦ f v = i))) := by
  obtain ⟨V, _, ⟨e⟩⟩ := hT
  let f₀ : Fin n → Fin ℓ := fun v ↦ (e v).1
  let g : Fin ℓ → ℕ := fun i ↦ #(univ.filter (fun v ↦ f₀ v = i))
  let σ := Tuple.sort g; let f : Fin n → Fin ℓ := fun v ↦ σ.symm (f₀ v)
  have hfib : ∀ i : Fin ℓ, #(univ.filter (fun v ↦ f v = i)) = g (σ i) := fun i ↦ by
    congr 1; ext v; simp [f, σ.symm_apply_eq]
  refine ⟨f, ?_, fun i j hij ↦ by dsimp; rw [hfib i, hfib j]; exact Tuple.monotone_sort g hij⟩
  ext u v; simp only [comap_adj, top_adj, ne_eq, f, σ.symm.injective.ne_iff]
  exact e.map_rel_iff.symm

private lemma exists_step_gap {P : ℕ → Prop} {m : ℕ} (hm : 1 ≤ m) (h0 : P 0) (hm_not : ¬ P m) :
    ∃ j < m, P j ∧ ¬ P (j + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hPm : P m
    · exact ⟨m, Nat.lt_succ_self m, hPm, hm_not⟩
    · rcases eq_or_ne m 0 with rfl | _
      · exact False.elim (hPm h0)
      · obtain ⟨j, hj, hPj, hPj1⟩ := ih (by omega) hPm; exact ⟨j, Nat.lt_succ_of_lt hj, hPj, hPj1⟩

/-- **Balancing dichotomy (core of Claim 4.4 `\label{ght}`)**: if `h` is balanced for `k ≥ 3` with
exponent `a`, then there exist constants `ε > 0` and `δ > 0` such that for all sufficiently
large `n`, every `n`-vertex complete `(k - 1)`-partite graph `T` either already has all parts of
size at least `ε * n`, or admits an `n`-vertex complete `(k - 1)`-partite graph `T'` with all parts
of size at least `ε * n` and `h T + δ * n ^ (a + 2) ≤ h T'`. -/
theorem GraphParameter.IsBalancedForWithExp.exists_minPart_or_improve {h : GraphParameter}
    {k : ℕ} {a : ℝ} (hBal : h.IsBalancedForWithExp k a) (hk : 3 ≤ k) :
    ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧ ∀ᶠ n in atTop, ∀ T : SimpleGraph (Fin n),
      IsCompleteMultipartiteWithParts (k - 1) T →
      IsCompleteMultipartiteWithRealMinPart (k - 1) (ε * (n : ℝ)) T ∨
        ∃ T' : SimpleGraph (Fin n),
          IsCompleteMultipartiteWithRealMinPart (k - 1) (ε * (n : ℝ)) T' ∧
          h T + δ * (n : ℝ) ^ (a + 2) ≤ h T' := by
  classical
  let ℓ : ℕ := k - 1; have hℓ : 2 ≤ ℓ := by omega
  obtain ⟨C₁, hC₁, hLip_ev⟩ := exists_lipschitz_editDist_of_isBalancedForWithExp hBal
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hLip_ev
  have hBal_d := (GraphParameter.isBalancedForWithExp_def h k a).mp hBal |>.2.2.2.2
  let ηSub : ℕ → {x : ℝ // 0 < x} := @Nat.rec (fun _ ↦ {x : ℝ // 0 < x})
    ⟨1 / (2 * (k : ℝ)), by positivity⟩ fun _ prev ↦
      let μ₀ : ℝ := prev.1 / (4 * (k : ℝ) ^ 2)
      have hμ₀ : 0 < μ₀ := by have := prev.2; positivity
      let d₀ : ℝ := (hBal_d μ₀ hμ₀).choose
      have hd₀ : 0 < d₀ := (hBal_d μ₀ hμ₀).choose_spec.choose_spec.choose_spec.1
      ⟨min (prev.1 / 2) (d₀ * μ₀ ^ 2 / (8 * (k : ℝ) * C₁)), by have := prev.2; positivity⟩
  let η : ℕ → ℝ := fun j ↦ (ηSub j).1; have hη_pos : ∀ j, 0 < η j := fun j ↦ (ηSub j).2
  let μ : ℕ → ℝ := fun j ↦ η j / (4 * (k : ℝ) ^ 2)
  have hμ_pos : ∀ j, 0 < μ j := fun j ↦ by have := hη_pos j; positivity
  let d : ℕ → ℝ := fun j ↦ (hBal_d (μ j) (hμ_pos j)).choose
  have hd_pos : ∀ j, 0 < d j := fun j ↦
    (hBal_d (μ j) (hμ_pos j)).choose_spec.choose_spec.choose_spec.1
  let Nd : ℕ → ℕ := fun j ↦ (hBal_d (μ j) (hμ_pos j)).choose_spec.choose_spec.choose
  have hd_spec : ∀ (j n : ℕ), Nd j ≤ n → ∀ G G' : SimpleGraph (Fin n),
      IsCompleteMultipartiteWithRealMinPart ℓ (μ j * (n : ℝ)) G → G' ≤ G →
      d j * (editDist G G' : ℝ) * (n : ℝ) ^ a ≤ h G - h G' := fun j n hn G G' hG hle ↦
    ((hBal_d (μ j) (hμ_pos j)).choose_spec.choose_spec.choose_spec.2.2 n hn G G' hG hle).1
  have hη_anti : Antitone η :=
    antitone_nat_of_succ_le fun j ↦ (min_le_left _ _).trans (by linarith [hη_pos j])
  have hμ_anti : Antitone μ := fun _ _ hij ↦
    div_le_div_of_nonneg_right (hη_anti hij) (by positivity)
  let ε : ℝ := min (η (ℓ - 1)) (μ (ℓ - 2))
  have hrange_ne : (Finset.range (ℓ - 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let gains : Finset ℝ := (Finset.range (ℓ - 1)).image (fun j ↦ d j * (μ j) ^ 2 / 2)
  let δ : ℝ := gains.min' (hrange_ne.image _)
  have hδ_pos : 0 < δ := by
    obtain ⟨j, _, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem gains (hrange_ne.image _))
    dsimp only [δ]; rw [← hmin]; have := hd_pos j; have := hμ_pos j; positivity
  let N₀ : ℕ := max (max 1 N₁)
    (max ((Finset.range (ℓ - 1)).sup Nd) (⌈(2 * (k : ℝ)) / μ (ℓ - 2)⌉₊ + 1))
  refine ⟨ε, δ, lt_min (hη_pos _) (hμ_pos _), hδ_pos, eventually_atTop.mpr ⟨N₀, fun n hn T hT ↦ ?_⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    Nat.cast_pos.mpr (((le_max_left 1 N₁).trans (le_max_left _ _)).trans hn)
  obtain ⟨f, hT_eq, hf_mono⟩ := exists_sorted_coloring_of_parts hT
  let W : Fin ℓ → Finset (Fin n) := fun i ↦ univ.filter (fun v ↦ f v = i)
  let i_max : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hW_max : η 0 * (n : ℝ) ≤ (#(W i_max) : ℝ) := by
    have hsum : n = ∑ i : Fin ℓ, #(W i) := (Fintype.card_fin n).symm.trans
      (Finset.card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ ↦ mem_univ _))
    have hle_sum : n ≤ ℓ * #(W i_max) := by
      calc n = ∑ i : Fin ℓ, #(W i) := hsum
        _ ≤ ∑ _i : Fin ℓ, #(W i_max) :=
            Finset.sum_le_sum fun i _ ↦ hf_mono (Fin.mk_le_mk.mpr (by omega))
        _ = ℓ * #(W i_max) := by simp
    have hreal : (n : ℝ) ≤ 2 * (k : ℝ) * (#(W i_max) : ℝ) := by
      have hℓk : (ℓ : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : ℓ ≤ 2 * k)
      calc (n : ℝ) ≤ ((ℓ * #(W i_max) : ℕ) : ℝ) := Nat.cast_le.mpr hle_sum
        _ = (ℓ : ℝ) * (#(W i_max) : ℝ) := Nat.cast_mul _ _
        _ ≤ 2 * (k : ℝ) * (#(W i_max) : ℝ) := mul_le_mul_of_nonneg_right hℓk (Nat.cast_nonneg _)
    change (1 / (2 * (k : ℝ))) * (n : ℝ) ≤ (#(W i_max) : ℝ)
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  by_cases hgood : η (ℓ - 1) * (n : ℝ) ≤ (#(W ⟨0, by omega⟩) : ℝ)
  · refine Or.inl (hT_eq ▸ isCompleteMultipartiteWithRealMinPart_comap_top f fun i ↦ ?_)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le).trans
      (hgood.trans (Nat.cast_le.mpr (hf_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))))
  · refine Or.inr ?_
    let P_idx : ℕ → Prop := fun j ↦
      if hj : j ≤ ℓ - 1 then η j * (n : ℝ) ≤ (#(W ⟨(ℓ - 1) - j, by omega⟩) : ℝ) else False
    obtain ⟨j, hj_lt, hPj, hPj1⟩ := exists_step_gap (P := P_idx) (by omega : 1 ≤ ℓ - 1)
      (by simpa [P_idx, i_max] using hW_max) (by simpa [P_idx] using hgood)
    have hj_le : j ≤ ℓ - 2 := by omega
    have hj1_le : j + 1 ≤ ℓ - 1 := by omega
    let r : ℕ := (ℓ - 1) - (j + 1)
    have hWr_lt : (#(W ⟨r, by omega⟩) : ℝ) < η (j + 1) * (n : ℝ) := by
      simp only [P_idx, hj1_le, ↓reduceDIte, not_le] at hPj1; exact hPj1
    have hWr1_ge : η j * (n : ℝ) ≤ (#(W ⟨r + 1, by omega⟩) : ℝ) := by
      simp only [P_idx, (by omega : j ≤ ℓ - 1), ↓reduceDIte] at hPj
      simpa [show (ℓ - 1) - j = r + 1 by omega] using hPj
    have hW_imax_ge : η j * (n : ℝ) ≤ (#(W i_max) : ℝ) :=
      hWr1_ge.trans (Nat.cast_le.mpr (hf_mono (Fin.mk_le_mk.mpr (by omega))))
    let s : ℕ := ⌈μ j * (n : ℝ)⌉₊
    have hμj_n_ge : 2 * (k : ℝ) ≤ μ j * (n : ℝ) := by
      have h1 : (2 * (k : ℝ)) / μ (ℓ - 2) ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((Nat.le_succ _).trans (((le_max_right _ _).trans (le_max_right _ _)).trans hn)))
      have h2 : 2 * (k : ℝ) ≤ μ (ℓ - 2) * (n : ℝ) := by
        linarith [(div_le_iff₀ (hμ_pos (ℓ - 2))).mp h1]
      exact h2.trans (mul_le_mul_of_nonneg_right (hμ_anti hj_le) hn_pos.le)
    have hs_pos : 1 ≤ s := Nat.ceil_pos.mpr (by have := hμ_pos j; positivity)
    have hs_lb : μ j * (n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
    have hs_ub : (s : ℝ) ≤ 2 * (μ j * (n : ℝ)) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ μ j * (n : ℝ) by have := hμ_pos j; positivity)
      have : (6 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * k)
      linarith
    have htotal_ub_real : (((r + 1) * s : ℕ) : ℝ) ≤ (η j / 2) * (n : ℝ) := by
      have hr1_le_k : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ k)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      calc (((r + 1) * s : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) * (s : ℝ) := by push_cast; ring
        _ ≤ (k : ℝ) * (2 * (μ j * (n : ℝ))) :=
            mul_le_mul hr1_le_k hs_ub (Nat.cast_nonneg _) (by have := hμ_pos j; positivity)
        _ = (η j / (2 * (k : ℝ))) * (n : ℝ) := by dsimp [μ]; field_simp; ring
        _ ≤ (η j / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (hη_pos j).le (by norm_num) (by linarith)) hn_pos.le
    have htotal_le_imax : (r + 1) * s ≤ #(W i_max) := Nat.cast_le.mp <|
      htotal_ub_real.trans (by linarith [mul_pos (hη_pos j) hn_pos])
    let emb := (W i_max).orderEmbOfFin rfl
    let U : Fin (r + 1) → Finset (Fin n) := fun p ↦
      univ.map ⟨fun q : Fin s ↦ emb ⟨p.1 * s + q.1,
        (Nat.add_lt_add_left q.2 _).trans_le ((by rw [Nat.add_mul, one_mul] :
          p.1 * s + s = (p.1 + 1) * s).trans_le
            ((Nat.mul_le_mul_right s p.2).trans htotal_le_imax))⟩,
        fun _ _ heq ↦ Fin.ext <| Nat.add_left_cancel (congrArg Fin.val (emb.injective heq))⟩
    have hU_card : ∀ p : Fin (r + 1), #(U p) = s := fun _ ↦ by simp [U]
    have hU_sub : ∀ p : Fin (r + 1), U p ⊆ W i_max := fun _ _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩; exact Finset.orderEmbOfFin_mem _ rfl _
    have hU_disj : Pairwise fun p₁ p₂ : Fin (r + 1) ↦ Disjoint (U p₁) (U p₂) := by
      intro p₁ p₂ hpne; rw [Finset.disjoint_left]; intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨q₁, _, hq₁⟩
      rcases Finset.mem_map.mp hx₂ with ⟨q₂, _, hq₂⟩
      have h1 := congrArg (· / s) (congrArg Fin.val (emb.injective (hq₁.trans hq₂.symm)))
      refine hpne (Fin.ext ?_)
      simpa [mul_comm p₁.1 s, mul_comm p₂.1 s, Nat.mul_add_div hs_pos,
        Nat.div_eq_of_lt q₁.2, Nat.div_eq_of_lt q₂.2] using h1
    let U_all : Finset (Fin n) := univ.biUnion U
    have hU_all_sub : U_all ⊆ W i_max := Finset.biUnion_subset.mpr fun p _ ↦ hU_sub p
    let f' : Fin n → Fin ℓ := fun v ↦
      if hv : ∃ p : Fin (r + 1), v ∈ U p then ⟨(Classical.choose hv).1, by omega⟩ else f v
    have hf'_of_mem : ∀ (p : Fin (r + 1)) {v : Fin n}, v ∈ U p → f' v = ⟨p.1, by omega⟩ := by
      intro p v hv; have hex : ∃ p', v ∈ U p' := ⟨p, hv⟩
      simp only [f', hex, ↓reduceDIte]
      have hp_eq : Classical.choose hex = p := by
        by_contra hne; exact Finset.disjoint_left.mp (hU_disj hne) (Classical.choose_spec hex) hv
      exact Fin.ext (congrArg (Fin.val : Fin (r + 1) → ℕ) hp_eq)
    have hf'_of_notMem : ∀ {v : Fin n}, v ∉ U_all → f' v = f v := fun {v} hv ↦ by
      have hno : ¬ ∃ p, v ∈ U p := fun ⟨p, hp⟩ ↦ hv (Finset.mem_biUnion.mpr ⟨p, mem_univ p, hp⟩)
      simp [f', hno]
    let T' : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin ℓ)).comap f'
    let V_rem : Finset (Fin n) := W i_max \ U_all
    have hV_rem_card_real : (η j / 2) * (n : ℝ) ≤ (#V_rem : ℝ) := by
      have hU_card_all : #U_all = (r + 1) * s := by
        rw [Finset.card_biUnion (fun _ _ _ _ h ↦ hU_disj h)]; simp [hU_card]
      have hcard_r : (#V_rem : ℝ) + (((r + 1) * s : ℕ) : ℝ) = (#(W i_max) : ℝ) := by
        rw [← hU_card_all]; exact_mod_cast Finset.card_sdiff_add_card_eq_card hU_all_sub
      linarith
    have hμ_le_half_η : μ j ≤ η j / 2 := by
      dsimp [μ]; have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_le_div_of_nonneg_left (hη_pos j).le (by norm_num) (by nlinarith)
    have hT'_parts_μ : IsCompleteMultipartiteWithRealMinPart ℓ (μ j * (n : ℝ)) T' := by
      refine isCompleteMultipartiteWithRealMinPart_comap_top f' fun m ↦ ?_
      by_cases hm_le : m.1 ≤ r
      · let p : Fin (r + 1) := ⟨m.1, by omega⟩
        have hsub : U p ⊆ univ.filter (fun v ↦ f' v = m) := fun v hv ↦
          Finset.mem_filter.mpr ⟨mem_univ v, (hf'_of_mem p hv).trans (Fin.ext rfl)⟩
        exact hs_lb.trans (by rw [← hU_card p]; exact_mod_cast Finset.card_le_card hsub)
      · by_cases hm_max : m = i_max
        · subst hm_max
          have hsub : V_rem ⊆ univ.filter (fun v ↦ f' v = i_max) := fun v hv ↦
            Finset.mem_filter.mpr ⟨mem_univ v, (hf'_of_notMem (Finset.mem_sdiff.mp hv).2).trans
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2⟩
          exact (mul_le_mul_of_nonneg_right hμ_le_half_η hn_pos.le).trans
            (hV_rem_card_real.trans (Nat.cast_le.mpr (Finset.card_le_card hsub)))
        · have hsub : W m ⊆ univ.filter (fun v ↦ f' v = m) := fun v hv ↦ by
            have hfm : f v = m := (Finset.mem_filter.mp hv).2
            have hvU : v ∉ U_all := fun hvU ↦ hm_max <|
              hfm.symm.trans (Finset.mem_filter.mp (hU_all_sub hvU)).2
            exact Finset.mem_filter.mpr ⟨mem_univ v, (hf'_of_notMem hvU).trans hfm⟩
          exact (mul_le_mul_of_nonneg_right (hμ_le_half_η.trans (by linarith [hη_pos j]))
            hn_pos.le).trans ((hWr1_ge.trans (Nat.cast_le.mpr
              (hf_mono (Fin.mk_le_mk.mpr (by omega))))).trans
                (Nat.cast_le.mpr (Finset.card_le_card hsub)))
    let T_mid : SimpleGraph (Fin n) := T ⊓ T'
    have hed_T_ub : (editDist T T_mid : ℝ) ≤ (k : ℝ) * η (j + 1) * (n : ℝ) ^ 2 := by
      let cover : Finset (Sym2 (Fin n)) := univ.biUnion fun p : Fin (r + 1) ↦
        (U p ×ˢ W ⟨p.1, by omega⟩).image fun xy ↦ s(xy.1, xy.2)
      have hed_cov : editDist T T_mid ≤ #cover :=
        editDist_le_card_of_le inf_le_left fun x y hTx hnmid ↦ by
          have hTxy : f x ≠ f y := by rw [hT_eq] at hTx; exact hTx
          have hT'xy : f' x = f' y := not_ne_iff.mp fun h' ↦ hnmid ⟨hTx, h'⟩
          by_cases hxU : x ∈ U_all
          · obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hxU
            have hyU : y ∉ U_all := fun hyU ↦ hTxy <|
              (Finset.mem_filter.mp (hU_all_sub hxU)).2.trans
                (Finset.mem_filter.mp (hU_all_sub hyU)).2.symm
            exact Finset.mem_biUnion.mpr ⟨p, mem_univ p, Finset.mem_image.mpr
              ⟨(x, y), Finset.mem_product.mpr ⟨hxp, Finset.mem_filter.mpr ⟨mem_univ y,
                (hf'_of_notMem hyU).symm.trans (hT'xy.symm.trans (hf'_of_mem p hxp))⟩⟩, rfl⟩⟩
          · have hyU : y ∈ U_all := by
              by_contra hyU
              exact hTxy ((hf'_of_notMem hxU).symm.trans (hT'xy.trans (hf'_of_notMem hyU)))
            obtain ⟨p, _, hyp⟩ := Finset.mem_biUnion.mp hyU
            exact Finset.mem_biUnion.mpr ⟨p, mem_univ p, Finset.mem_image.mpr
              ⟨(y, x), Finset.mem_product.mpr ⟨hyp, Finset.mem_filter.mpr ⟨mem_univ x,
                (hf'_of_notMem hxU).symm.trans (hT'xy.trans (hf'_of_mem p hyp))⟩⟩, Sym2.eq_swap⟩⟩
      have hcov_card : #cover ≤ ∑ p : Fin (r + 1), n * #(W ⟨p.1, by omega⟩) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦
          Finset.card_image_le.trans ((Finset.card_product _ _).trans_le
            (Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))))
      have hterm_le : ∀ p : Fin (r + 1),
          ((n * #(W ⟨p.1, by omega⟩) : ℕ) : ℝ) ≤ η (j + 1) * (n : ℝ) ^ 2 := fun p ↦ by
        have hpW : (#(W ⟨p.1, by omega⟩) : ℝ) ≤ η (j + 1) * (n : ℝ) :=
          (Nat.cast_le.mpr (hf_mono (Fin.mk_le_mk.mpr (by omega : p.1 ≤ r)))).trans hWr_lt.le
        rw [Nat.cast_mul]; nlinarith
      have hr1_le_k : ((r + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ k)
      calc (editDist T T_mid : ℝ)
          ≤ ∑ p : Fin (r + 1), ((n * #(W ⟨p.1, by omega⟩) : ℕ) : ℝ) := by
            exact_mod_cast hed_cov.trans hcov_card
        _ ≤ ∑ _p : Fin (r + 1), η (j + 1) * (n : ℝ) ^ 2 := Finset.sum_le_sum fun p _ ↦ hterm_le p
        _ = ((r + 1 : ℕ) : ℝ) * (η (j + 1) * (n : ℝ) ^ 2) := by simp
        _ ≤ (k : ℝ) * η (j + 1) * (n : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_right hr1_le_k
              (show 0 ≤ η (j + 1) * (n : ℝ) ^ 2 by have := hη_pos (j + 1); positivity)
            linarith
    have hed_T'_lb : (μ j) ^ 2 * (n : ℝ) ^ 2 ≤ (editDist T' T_mid : ℝ) := by
      let p₀ : Fin (r + 1) := ⟨0, by omega⟩
      have hdisj_0_rem : Disjoint (U p₀) V_rem := Finset.disjoint_left.mpr fun x hx0 hxrem ↦
        (Finset.mem_sdiff.mp hxrem).2 (Finset.mem_biUnion.mpr ⟨p₀, mem_univ p₀, hx0⟩)
      have hinj_sym : Set.InjOn (fun xy : Fin n × Fin n ↦ s(xy.1, xy.2))
          ((U p₀ ×ˢ V_rem : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
        rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact False.elim (Finset.disjoint_left.mp hdisj_0_rem h₁.1 h₂.2)
      have hnat_lb : s * #V_rem ≤ editDist T' T_mid := by
        rw [← hU_card p₀, ← Finset.card_product, ← Finset.card_image_of_injOn hinj_sym]
        refine card_le_editDist_of_le inf_le_right fun e he ↦ ?_
        rcases Finset.mem_image.mp he with ⟨⟨x, y⟩, hxy, rfl⟩
        obtain ⟨hx0, hyrem⟩ := Finset.mem_product.mp hxy
        obtain ⟨hyW, hyU⟩ := Finset.mem_sdiff.mp hyrem
        have hT'_adj : T'.Adj x y := by
          change f' x ≠ f' y
          rw [hf'_of_mem p₀ hx0, (hf'_of_notMem hyU).trans (Finset.mem_filter.mp hyW).2]
          simp [i_max, Fin.ext_iff]; omega
        have hnT_adj : ¬ T.Adj x y := by
          rw [hT_eq]; change ¬ f x ≠ f y; rw [not_not,
            (Finset.mem_filter.mp (hU_sub p₀ hx0)).2, (Finset.mem_filter.mp hyW).2]
        exact ⟨hT'_adj, fun hmid ↦ hnT_adj hmid.1⟩
      have hvrem_lb : μ j * (n : ℝ) ≤ (#V_rem : ℝ) :=
        (mul_le_mul_of_nonneg_right hμ_le_half_η hn_pos.le).trans hV_rem_card_real
      calc (μ j) ^ 2 * (n : ℝ) ^ 2 = (μ j * (n : ℝ)) * (μ j * (n : ℝ)) := by ring
        _ ≤ (s : ℝ) * (#V_rem : ℝ) :=
            mul_le_mul hs_lb hvrem_lb (by have := hμ_pos j; positivity) (Nat.cast_nonneg _)
        _ ≤ (editDist T' T_mid : ℝ) := by exact_mod_cast hnat_lb
    have hrpow_split2 : (n : ℝ) ^ 2 * (n : ℝ) ^ a = (n : ℝ) ^ (a + 2) := by
      rw [Real.rpow_add hn_pos a 2, Real.rpow_two, mul_comm]
    have hloss : h T - h T_mid ≤ (d j * (μ j) ^ 2 / 8) * (n : ℝ) ^ (a + 2) := by
      have hLip_T := (le_abs_self _).trans
        (hN₁ n (((le_max_right 1 N₁).trans (le_max_left _ _)).trans hn) T T_mid)
      have hst : η (j + 1) ≤ d j * (μ j) ^ 2 / (8 * (k : ℝ) * C₁) := min_le_right _ _
      have h3 : C₁ * (k : ℝ) * η (j + 1) ≤ d j * (μ j) ^ 2 / 8 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 8 * (k : ℝ) * C₁ by positivity)).mp hst; linarith
      calc h T - h T_mid
          ≤ C₁ * ((k : ℝ) * η (j + 1) * (n : ℝ) ^ 2) * (n : ℝ) ^ a := hLip_T.trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hed_T_ub hC₁.le) (by positivity))
        _ = (C₁ * (k : ℝ) * η (j + 1)) * (n : ℝ) ^ (a + 2) := by rw [← hrpow_split2]; ring
        _ ≤ (d j * (μ j) ^ 2 / 8) * (n : ℝ) ^ (a + 2) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
    have hgain : d j * (μ j) ^ 2 * (n : ℝ) ^ (a + 2) ≤ h T' - h T_mid := by
      have hNd_le : Nd j ≤ n := ((Finset.le_sup (f := Nd) (Finset.mem_range.mpr hj_lt)).trans
        ((le_max_left _ _).trans (le_max_right _ _))).trans hn
      calc d j * (μ j) ^ 2 * (n : ℝ) ^ (a + 2)
          = d j * ((μ j) ^ 2 * (n : ℝ) ^ 2) * (n : ℝ) ^ a := by rw [← hrpow_split2]; ring
        _ ≤ d j * (editDist T' T_mid : ℝ) * (n : ℝ) ^ a := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hed_T'_lb (hd_pos j).le) (by positivity)
        _ ≤ h T' - h T_mid := hd_spec j n hNd_le T' T_mid hT'_parts_μ inf_le_right
    refine ⟨T', hT'_parts_μ.mono (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (hμ_anti hj_le)) hn_pos.le), ?_⟩
    have hδ_j : δ * (n : ℝ) ^ (a + 2) ≤ (d j * (μ j) ^ 2 / 2) * (n : ℝ) ^ (a + 2) :=
      mul_le_mul_of_nonneg_right
        (Finset.min'_le gains _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_lt)))
        (by positivity)
    have : 0 < d j * (μ j) ^ 2 * (n : ℝ) ^ (a + 2) := by
      have := hd_pos j; have := hμ_pos j; positivity
    linarith

/-- **Claim 4.4 (`\label{ght}`)**: for a balanced parameter `h` (`a ≥ 0`, `k ≥ 3`) and any suitable
partition `P` of abstract chromatic number `k`, if `G n` is an extremal allowed sequence and
`T n` is a sequence of complete `(k - 1)`-partite graphs within `o(n ^ 2)` edge edits of `G n`,
then `T n` eventually has minimum part size at least `ε * n` for some constant `ε > 0`. -/
theorem GraphParameter.IsBalancedForWithExp.eventually_realMinPart_of_editDist_littleO
    {h : GraphParameter} {k : ℕ} {a : ℝ} {P : GraphPartition}
    (hBal : h.IsBalancedForWithExp k a) (hk : 3 ≤ k)
    (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞))
    {G T : ∀ n, SimpleGraph (Fin n)}
    (hG_eq : ∀ᶠ n in atTop, h (G n) = partitionTuranFun h n P)
    (hT_parts : ∀ᶠ n in atTop, IsCompleteMultipartiteWithParts (k - 1) (T n))
    (hEdit : (fun n ↦ (editDist (G n) (T n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ 2)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n : ℕ in atTop, IsCompleteMultipartiteWithRealMinPart (k - 1) (ε * (n : ℝ)) (T n) := by
  obtain ⟨ε, δ, hε, hδ, hDich⟩ := hBal.exists_minPart_or_improve hk
  obtain ⟨C₁, hC₁, hLip⟩ := exists_lipschitz_editDist_of_isBalancedForWithExp hBal
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((hSuit.abstractChromaticNumber_eq_coe_iff).mp hChi).2.1
  let N_m : ℕ := ⌈(m₀ : ℝ) / ε⌉₊ + 1
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 N_m), hDich, hLip, hG_eq, hT_parts,
    hEdit.bound (show 0 < δ / (2 * C₁) by positivity)] with n hn hdich hlip hGeq hTp hedit
  rcases hdich (T n) hTp with hmin | ⟨T', hT'_min, hT'_gain⟩
  · exact hmin
  · exfalso
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((le_max_left 1 N_m).trans hn)
    have hT'_all : P.allowed T' := hm₀ m₀ le_rfl T' <|
      isCompleteMultipartiteWithMinPart_of_realMinPart hε ((Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((Nat.le_succ _).trans ((le_max_right 1 N_m).trans hn)))) hT'_min
    have hT'_ub : h T' ≤ h (G n) := hGeq.symm ▸ le_partitionTuranFun h hT'_all
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hedit
    have hdiff : h (G n) - h (T n) ≤ (δ / 2) * (n : ℝ) ^ (a + 2) := by
      calc h (G n) - h (T n)
          ≤ C₁ * ((δ / (2 * C₁)) * (n : ℝ) ^ 2) * (n : ℝ) ^ a :=
            ((le_abs_self _).trans (hlip (G n) (T n))).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hedit hC₁.le) (by positivity))
        _ = (δ / 2) * ((n : ℝ) ^ 2 * (n : ℝ) ^ a) := by field_simp
        _ = (δ / 2) * (n : ℝ) ^ (a + 2) := by
            rw [Real.rpow_add hn_pos a 2, Real.rpow_two]; ring
    have : (0 : ℝ) < (n : ℝ) ^ (a + 2) := by positivity
    nlinarith

/-- **Unconditional weak `k`-ESS-stability transfer for balanced parameters**: if `h` is weakly
`k`-ESS-stable and balanced (`a ≥ 0`), then `h` is weakly `k`-ESS-stable with respect to every
Turán-suitable `GraphPartition` `P` of abstract chromatic number `k` (without requiring
`P.IsHereditary`). -/
theorem GraphParameter.IsBalancedForNonneg.isWeaklyESSStableWrt_of_isSuitable
    {h : GraphParameter} {k : ℕ} {P : GraphPartition}
    (hStab : h.IsWeaklyESSStable k) (hBal : h.IsBalancedForNonneg k)
    (hSuit : P.IsSuitable) (hChi : P.abstractChromaticNumber = (k : ℕ∞)) :
    h.IsWeaklyESSStableWrt k P := by
  have hk2 : 2 ≤ k := hStab.1.two_le
  rcases eq_or_lt_of_le hk2 with rfl | hk3
  · refine GraphParameter.IsWeaklyESSStable.wrt_of_isSuitable_of_minPart hStab hSuit hChi ?_
    intro _ _ _ _ T hT_parts _; refine ⟨T, fun m ↦ ?_, by simp⟩
    filter_upwards [eventually_ge_atTop m, hT_parts] with n hn ⟨_, _, ⟨e⟩⟩
    have : Subsingleton (Fin (2 - 1)) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    have hbot : T n = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      exact fun huv ↦ (e.map_rel_iff.mpr huv) (Subsingleton.elim (e u).1 (e v).1)
    exact hbot ▸ isCompleteMultipartiteWithMinPart_one_bot hn
  · obtain ⟨a, ha, hExp⟩ := (GraphParameter.isBalancedForNonneg_def h k).mp hBal
    obtain ⟨ε, δ, hε, hδ, hDich⟩ := hExp.exists_minPart_or_improve hk3
    obtain ⟨C₀, hC₀, hGrowth⟩ := exists_abs_le_rpow_add_two hExp ha
    refine GraphParameter.IsWeaklyESSStable.wrt_of_isSuitable_of_minPart hStab hSuit hChi ?_
    intro _ _ F hF_chi T hT_parts hT_o
    have hnot_col : ¬ F.Colorable (k - 1) := by
      rw [← chromaticNumber_le_iff_colorable, hF_chi]
      exact fun hle ↦ absurd (Nat.cast_le.mp hle) (by omega)
    have hT_realMin : ∀ᶠ n : ℕ in atTop,
        IsCompleteMultipartiteWithRealMinPart (k - 1) (ε * (n : ℝ)) (T n) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ), hDich, hGrowth, hT_parts,
        hT_o.bound (show 0 < δ / (2 * C₀) by positivity)] with n hn1 hdich hgrow hTp hto
      rcases hdich (T n) hTp with hmin | ⟨T', hT'_min, hT'_gain⟩
      · exact hmin
      · exfalso
        obtain ⟨Vp, _, _, ⟨e⟩⟩ :=
          (isCompleteMultipartiteWithRealMinPart_def _ _ _).mp hT'_min
        have hT'_le_tur : h T' ≤ turanTypeFun h n F := le_turanTypeFun h
          ((free_congr .refl e).mpr (free_of_colorable hnot_col
            (by simpa using completeMultipartiteGraph.colorable Vp)))
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have : (0 : ℝ) < (n : ℝ) ^ (a + 2) := by positivity
        have h2 : (δ / (2 * C₀)) * ‖h (T n)‖ ≤ (δ / 2) * (n : ℝ) ^ (a + 2) :=
          (mul_le_mul_of_nonneg_left (hgrow (T n)) (by positivity)).trans_eq (by field_simp)
        have h1 : turanTypeFun h n F - h (T n) ≤ ‖turanTypeFun h n F - h (T n)‖ := le_abs_self _
        nlinarith
    refine ⟨T, fun m ↦ ?_, by simp⟩
    filter_upwards [eventually_ge_atTop (⌈(m : ℝ) / ε⌉₊ + 1), hT_realMin] with n hn hmin
    exact isCompleteMultipartiteWithMinPart_of_realMinPart hε
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans hn))) hmin

end BalancedStability

end Papers.arxiv_2410_09617
