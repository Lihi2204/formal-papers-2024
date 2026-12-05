module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Papers.arxiv_2405_06121.Defs
public import Papers.arxiv_2405_06121.GaspPrecomp
public import Papers.arxiv_2405_06121.Grasp
public import Papers.arxiv_2405_06121.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Monotonicity, Crossover Thresholds, $\mathsf{GRASP}$ vs. $\mathsf{GASP}_r$, and Table 2

Formalization of Sections 3.4, 5 (split $\mathsf{GRASP}$ prose), 5.3 (`thm:span_vs_gasp`), and 6
(`sec:comparison`, `tab:comparison`) of `arXiv:2405.06121v3` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_06121

/-! ### Section 1: Monotonicity of `N_r^{pre}` in Chain Length `r` (Sections 3.4 & 6) -/

/-- Positive-part reformulation of `N_r^{pre}` (Sections 3.4 & 6). -/
theorem gaspPrecompServers_posPart_eq {K L T r : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr1 : 1 ≤ r) (hr : r ≤ min K T) :
    let V := (K + T - 1) / K; let K₀ := (K + T - 1) % K
    (gaspPrecompServers K L T r : ℤ) = (K : ℤ) * L + (K + T - 1 : ℤ) +
      max 0 ((T : ℤ) + ((L : ℤ) - 1 - (V : ℤ)) * (r : ℤ) - (min r K₀ : ℤ)) := by
  dsimp only
  rw [gaspPrecompServers_eq hK hL hT hr1 (le_trans hr (Nat.min_le_left K T))
    (le_trans hr (Nat.min_le_right K T))]
  set U := T / r; set r₀ := T % r; set V := (K + T - 1) / K
  set K₀ := (K + T - 1) % K; set W := L + U - 1
  have hr₀_lt : r₀ < r := Nat.mod_lt T hr1
  have hUrZ : (U : ℤ) * r + r₀ = T := by exact_mod_cast Nat.div_add_mod' T r
  have hVKZ : (V : ℤ) * K + K₀ = (K : ℤ) + T - 1 := by
    have hVK : (V : ℤ) * K + K₀ = ((K + T - 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_add_mod' (K + T - 1) K
    omega
  have hW_eq : (W : ℤ) = (L : ℤ) + U - 1 := by
    have hW : W = L + U - 1 := rfl
    have := Nat.div_pos (le_trans hr (Nat.min_le_right K T)) hr1
    zify [show 1 ≤ L + U by omega] at hW; exact hW
  have hExpr : (T : ℤ) + ((L : ℤ) - 1 - V) * r - min (r : ℤ) K₀ =
      ((W : ℤ) - V) * r + r₀ - min (r : ℤ) K₀ := by
    rw [← hUrZ, show (L : ℤ) - 1 - V = (W : ℤ) - V - U by linarith [hW_eq]]; ring
  have hBase : ((K * L + V * K : ℕ) : ℤ) = (K : ℤ) * L + (K + T - 1 : ℤ) - K₀ := by
    push_cast; linarith [hVKZ]
  change (((K * L + V * K) + if V < W then max r K₀ + r * (W - (V + 1)) + r₀
      else if V = W then max r₀ K₀ else K₀ : ℕ) : ℤ) = _
  rw [Nat.cast_add, hBase, hExpr]
  have hK₀nn : (0 : ℤ) ≤ K₀ := Int.natCast_nonneg K₀; have hrnn : (0 : ℤ) ≤ r :=
    Int.natCast_nonneg r
  have hmin_le : min (r : ℤ) K₀ ≤ r := min_le_left _ _
  have hmin_nn : 0 ≤ min (r : ℤ) K₀ := le_min hrnn hK₀nn
  split_ifs with hlt heq
  · have hWV : ((W - (V + 1) : ℕ) : ℤ) = (W : ℤ) - V - 1 := by
      rw [Nat.cast_sub (by omega : V + 1 ≤ W)]; push_cast; ring
    have := le_mul_of_one_le_left hrnn (by omega : (1 : ℤ) ≤ (W : ℤ) - V)
    rw [max_eq_right (by omega : 0 ≤ ((W : ℤ) - V) * r + r₀ - min (r : ℤ) K₀)]
    push_cast [Nat.cast_max, Nat.cast_min, hWV]
    have : (r : ℤ) * ((W : ℤ) - V - 1) = ((W : ℤ) - V) * r - r := by ring
    linarith [max_add_min (r : ℤ) K₀]
  · rw [show (W : ℤ) - V = 0 by omega, zero_mul, zero_add]
    push_cast [Nat.cast_max, Nat.cast_min]
    omega
  · have hneg := mul_le_mul_of_nonneg_right (by omega : (W : ℤ) - V ≤ -1) hrnn
    rw [neg_one_mul] at hneg
    rw [max_eq_left (by omega : ((W : ℤ) - V) * r + r₀ - min (r : ℤ) K₀ ≤ 0)]
    ring

/-- Monotonicity of `N_r^{pre}` (Sections 3.4 & 6): when `(K + T - 1) / K + 2 ≤ L`. -/
theorem gaspPrecompServers_mono_of_le {K L T r₁ r₂ : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hV : (K + T - 1) / K + 2 ≤ L)
    (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ min K T) :
    gaspPrecompServers K L T r₁ ≤ gaspPrecompServers K L T r₂ := by
  have h1 := gaspPrecompServers_posPart_eq hK hL hT hr1 (le_trans hr12 hr2)
  have h2 := gaspPrecompServers_posPart_eq hK hL hT (le_trans hr1 hr12) hr2
  dsimp only at h1 h2; set V := (K + T - 1) / K
  have := le_mul_of_one_le_left (by omega : (0 : ℤ) ≤ r₂ - r₁) (by omega : 1 ≤ (L : ℤ) - 1 - V)
  have : ((L : ℤ) - 1 - V) * r₁ ≤ ((L : ℤ) - 1 - V) * r₂ - ((r₂ : ℤ) - r₁) := by
    linarith [show ((L : ℤ) - 1 - V) * ((r₂ : ℤ) - r₁) =
      ((L : ℤ) - 1 - V) * r₂ - ((L : ℤ) - 1 - V) * r₁ by ring]
  omega

/-- Antitonicity of `N_r^{pre}` (Sections 3.4 & 6): when `L ≤ (K + T - 1) / K + 1`. -/
theorem gaspPrecompServers_antimono_of_gt {K L T r₁ r₂ : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hV : L ≤ (K + T - 1) / K + 1)
    (hr1 : 1 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ min K T) :
    gaspPrecompServers K L T r₂ ≤ gaspPrecompServers K L T r₁ := by
  have h1 := gaspPrecompServers_posPart_eq hK hL hT hr1 (le_trans hr12 hr2)
  have h2 := gaspPrecompServers_posPart_eq hK hL hT (le_trans hr1 hr12) hr2
  dsimp only at h1 h2; set V := (K + T - 1) / K
  have := mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr hr12) (by omega : (L : ℤ) - 1 - V ≤ 0); omega

/-- Endpoint optimality of `N_r^{pre}` (Sections 3.4 & 6). -/
theorem gaspPrecompServers_min_eq_endpoints {K L T r : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr1 : 1 ≤ r) (hr : r ≤ min K T) :
    min (gaspSmallPrecompServers K L T) (gaspBigPrecompServers K L T) ≤
      gaspPrecompServers K L T r := by
  by_cases hV : (K + T - 1) / K + 2 ≤ L
  · rw [gaspSmallPrecompServers_def]
    exact le_trans (min_le_left _ _) (gaspPrecompServers_mono_of_le hK hL hT hV le_rfl hr1 hr)
  · rw [gaspBigPrecompServers_def]
    exact le_trans (min_le_right _ _)
      (gaspPrecompServers_antimono_of_gt hK hL hT (by omega) hr1 hr le_rfl)

/-- Endpoint optimality across independent orientations (Section 3.4). -/
theorem gaspPrecompServers_orient_min_eq_endpoints {K L T r₁ r₂ : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hr1_lo : 1 ≤ r₁) (hr1_hi : r₁ ≤ min K T) (hr2_lo : 1 ≤ r₂) (hr2_hi : r₂ ≤ min L T) :
    min (symmGaspSmallPrecompServers K L T) (symmGaspBigPrecompServers K L T) ≤
      min (gaspPrecompServers K L T r₁) (gaspPrecompServers L K T r₂) := by
  have := gaspPrecompServers_min_eq_endpoints hK hL hT hr1_lo hr1_hi
  have := gaspPrecompServers_min_eq_endpoints hL hK hT hr2_lo hr2_hi
  rw [symmGaspSmallPrecompServers_def, symmGaspBigPrecompServers_def,
    symmGaspPrecompServers_def, ← gaspSmallPrecompServers_def, ← gaspSmallPrecompServers_def]; omega

/-- Symmetrized endpoint optimality of `\widehat{N}_r^{pre}` (Sections 3.4 & 6). -/
theorem symmGaspPrecompServers_min_eq_endpoints {K L T r : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hr1 : 1 ≤ r) (hr : r ≤ min (min K L) T) :
    min (symmGaspSmallPrecompServers K L T) (symmGaspBigPrecompServers K L T) ≤
      symmGaspPrecompServers K L T r := by
  rw [symmGaspPrecompServers_def]
  exact gaspPrecompServers_orient_min_eq_endpoints hK hL hT hr1 (by omega) hr1 (by omega)

private lemma gasp4_band {T r hi : ℕ} (P : Finset ℕ) (f : ℕ → ℕ)
    (hT_lt : 18 + T < 32) (hhi : 32 ≤ hi) (hfm : ∀ t < T, 4 * (t / r) + t % r = f t)
    (hP : ∀ x ∈ P, (18 + T < x ∧ x < 32) ∧ ∃ t < T, ∃ ℓ < 4, 16 + f t + 4 * ℓ = x)
    (hC : ∀ n, 32 ≤ n → n ≤ hi → ∃ t < T, 32 + f t ≤ n ∧ n < 32 + f t + T)
    (h4 : ∀ t < T, ∀ ℓ < 4, 16 + f t + 4 * ℓ ≤ 18 + T ∨ 16 + f t + 4 * ℓ ∈ P ∨
      (32 ≤ 16 + f t + 4 * ℓ ∧ 16 + f t + 4 * ℓ ≤ hi))
    (h5 : ∀ t < T, 32 + f t + (T - 1) ≤ hi) :
    gaspNoPrecompServers 4 4 T r = 19 + T + P.card + (hi - 31) := by
  have hTpos : 0 < T := by obtain ⟨t, ht, _⟩ := hC 32 le_rfl hhi; omega
  set S : Finset ℕ := Finset.Icc 0 (18 + T) ∪ P ∪ Finset.Icc 32 hi
  have hcard : S.card = 19 + T + P.card + (hi - 31) := by
    dsimp [S]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hx2 ↦ by
        rw [Finset.mem_Icc] at hx2; simp only [Finset.mem_union, Finset.mem_Icc] at hx
        rcases hx with h | hxP <;> [omega; linarith [(hP x hxP).1.2]]),
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hxP ↦ by
        rw [Finset.mem_Icc] at hx; linarith [(hP x hxP).1.1]), Nat.card_Icc, Nat.card_Icc]; omega
  have hS : fullTableSet (gaspAlphaI 4) (gaspAlphaR 4 4 T r) (gaspBetaI 4 4) (gaspBetaR 4 4 T) =
      S.image (fun n : ℕ ↦ (n : ℤ)) := by
    ext z; simp only [Finset.mem_image, mem_fullTableSet_iff, mem_activeTableSet_iff,
      mem_redBlockSet_iff, mem_blueBlockSet_iff, mem_greenBlockSet_iff, mem_precompCornerSet_iff,
      gaspAlphaI_apply, gaspBetaI_apply, gaspBetaR_apply, gaspAlphaR_apply]
    constructor
    · rintro ((⟨k, ℓ, rfl⟩ | ⟨k, t, rfl⟩ | ⟨t, ℓ, rfl⟩) | ⟨t, t', rfl⟩)
      · exact ⟨k.1 + 4 * ℓ.1, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)), by push_cast; ring⟩
      · exact ⟨k.1 + 16 + t.1, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)), by push_cast; ring⟩
      · refine ⟨16 + f t.1 + 4 * ℓ.1, ?_, by
          have := congrArg (Nat.cast (R := ℤ)) (hfm t.1 t.2); push_cast at this ⊢; linarith⟩
        simp only [S, Finset.mem_union, Finset.mem_Icc]
        rcases h4 t.1 t.2 ℓ.1 ℓ.2 with h | h | h
        · exact Or.inl (Or.inl ⟨Nat.zero_le _, h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · refine ⟨32 + f t.1 + t'.1, ?_, by
          have := congrArg (Nat.cast (R := ℤ)) (hfm t.1 t.2); push_cast at this ⊢; linarith⟩
        simp only [S, Finset.mem_union, Finset.mem_Icc]; have :=
          h5 t.1 t.2; exact Or.inr ⟨by omega, by omega⟩
    · rintro ⟨n, hn, rfl⟩; simp only [S, Finset.mem_union, Finset.mem_Icc] at hn
      rcases hn with (hn | hn) | hn
      · by_cases h16 : n < 16
        · exact Or.inl (Or.inl ⟨⟨n % 4, Nat.mod_lt n (by omega)⟩, ⟨n / 4, by omega⟩,
            by dsimp only; exact_mod_cast (by omega : n % 4 + 4 * (n / 4) = n)⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨⟨min (n - 16) 3, by omega⟩,
            ⟨n - 16 - min (n - 16) 3, by omega⟩,
            by dsimp only; exact_mod_cast (by omega : min (n - 16) 3 + (16 +
              (n - 16 - min (n - 16) 3)) = n)⟩))
      · obtain ⟨t, ht, ℓ, hℓ, hx⟩ := (hP n hn).2
        exact Or.inl (Or.inr (Or.inr ⟨⟨t, ht⟩, ⟨ℓ, hℓ⟩, by
          have h1 := congrArg (Nat.cast (R := ℤ)) (hfm t ht)
          have h2 := congrArg (Nat.cast (R := ℤ)) hx
          push_cast at h1 h2 ⊢; linarith⟩))
      · obtain ⟨t, ht, _, _⟩ := hC n hn.1 hn.2
        exact Or.inr ⟨⟨t, ht⟩, ⟨n - (32 + f t), by omega⟩, by
          have h1 := congrArg (Nat.cast (R := ℤ)) (hfm t ht)
          have h2 : ((n - (32 + f t) : ℕ) : ℤ) = (n : ℤ) - (32 + f t) := by omega
          push_cast at h1 ⊢; linarith⟩
  rw [gaspNoPrecompServers_def, serverCount_def, hS,
    Finset.card_image_of_injective _ Nat.cast_injective, hcard]

private lemma gasp4_mid {T r a b c d hi : ℕ}
    (hT_lt : 18 + T < 32) (hhi : 32 ≤ hi) (hTr : T ≤ 2 * r) (hr : 1 ≤ r) (hab : a ≤ b)
    (hbc : b < c) (hcd : c ≤ d) (ha : 18 + T < a) (hd : d < 32)
    (hP : ∀ x, (a ≤ x ∧ x ≤ b) ∨ (c ≤ x ∧ x ≤ d) → x % 4 < r ∧ x % 4 < T)
    (hC : ∀ n, 32 ≤ n → n ≤ hi → ∃ t < T,
      32 + (if t < r then t else 4 + t - r) ≤ n ∧ n < 32 + (if t < r then t else 4 + t - r) + T)
    (h4 : ∀ t < T, ∀ ℓ < 4, 16 + (if t < r then t else 4 + t - r) + 4 * ℓ ≤ 18 + T ∨
      (a ≤ 16 + (if t < r then t else 4 + t - r) + 4 * ℓ ∧
        16 + (if t < r then t else 4 + t - r) + 4 * ℓ ≤ b) ∨
      (c ≤ 16 + (if t < r then t else 4 + t - r) + 4 * ℓ ∧
        16 + (if t < r then t else 4 + t - r) + 4 * ℓ ≤ d) ∨
      (32 ≤ 16 + (if t < r then t else 4 + t - r) + 4 * ℓ ∧
        16 + (if t < r then t else 4 + t - r) + 4 * ℓ ≤ hi))
    (h5 : ∀ t < T, 32 + (if t < r then t else 4 + t - r) + (T - 1) ≤ hi) :
    gaspNoPrecompServers 4 4 T r = 19 + T + ((b + 1 - a) + (d + 1 - c)) + (hi - 31) := by
  set P : Finset ℕ := Finset.Icc a b ∪ Finset.Icc c d
  rw [← show P.card = (b + 1 - a) + (d + 1 - c) by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega), Nat.card_Icc, Nat.card_Icc]]
  refine gasp4_band P (fun t ↦ if t < r then t else 4 + t - r) hT_lt hhi ?_ ?_ hC ?_ h5
  · intro t _; have hdm := Nat.div_add_mod t r; have hml := Nat.mod_lt t hr; split_ifs with htr
    · rw [Nat.div_eq_of_lt htr, Nat.mod_eq_of_lt htr]; omega
    · have := Nat.div_pos (by omega : r ≤ t) hr
      have := (Nat.div_lt_iff_lt_mul hr).mpr (by omega : t < 2 * r)
      have hdiv : t / r = 1 := by omega
      rw [hdiv] at hdm ⊢; omega
  · intro x hx; simp only [P, Finset.mem_union, Finset.mem_Icc] at hx
    obtain ⟨hmr, hmT⟩ := hP x hx
    have hx_lo : 18 + T < x := by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hx_hi : x < 32 := by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    exact ⟨⟨hx_lo, hx_hi⟩, x % 4, hmT, (x - 16) / 4, by omega,
      by rw [ite_eq_left_iff.mpr fun hc ↦ absurd hmr hc]; omega⟩
  · intro t ht ℓ hℓ; simp only [P, Finset.mem_union,
    Finset.mem_Icc]; rcases h4 t ht ℓ hℓ with h | h | h | h <;> tauto

/-- Intermediate `r` strictly beats endpoints without precomputation at `K = L = 4, T ∈ {4, 5, 6}`
(Section 3.4). -/
theorem example_KL4_noPrecomp_intermediate :
    (gaspNoPrecompServers 4 4 4 2 = 36 ∧
      gaspNoPrecompServers 4 4 4 2 < gaspNoPrecompServers 4 4 4 1 ∧
      gaspNoPrecompServers 4 4 4 2 < gaspNoPrecompServers 4 4 4 4) ∧
    (gaspNoPrecompServers 4 4 5 3 = 40 ∧
      gaspNoPrecompServers 4 4 5 3 < gaspNoPrecompServers 4 4 5 1 ∧
      gaspNoPrecompServers 4 4 5 3 < gaspNoPrecompServers 4 4 5 4) ∧
    (gaspNoPrecompServers 4 4 6 3 = 42 ∧
      gaspNoPrecompServers 4 4 6 3 < gaspNoPrecompServers 4 4 6 1 ∧
      gaspNoPrecompServers 4 4 6 3 < gaspNoPrecompServers 4 4 6 4) := by
  have hr4 : ∀ T, 4 ≤ T → T ≤ 6 → gaspNoPrecompServers 4 4 T 4 = 31 + 2 * T := fun T h4 h6 ↦ by
    rw [gasp4_band (r := 4) (hi := 30 + 2 * T) (Finset.Icc (19 + T) 31) (fun t ↦ t)
      (by omega) (by omega) (fun t _ ↦ by have := Nat.div_add_mod t 4; omega)
      (fun x hx ↦ by rw [Finset.mem_Icc] at hx; exact ⟨by omega, (x - 16) % 4, by omega,
        (x - 16) / 4, by omega, by omega⟩)
      (fun n _ _ ↦ ⟨min (n - 32) (T - 1), by omega, by omega, by omega⟩)
      (fun t _ ℓ _ ↦ by
        by_cases h1 : 16 + t + 4 * ℓ ≤ 18 + T
        · exact Or.inl h1
        · by_cases h2 : 32 ≤ 16 + t + 4 * ℓ
          · exact Or.inr (Or.inr ⟨h2, by omega⟩)
          · exact Or.inr (Or.inl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
      (fun _ _ ↦ by omega), Nat.card_Icc]; omega
  have hr1 : ∀ T, 4 ≤ T → T ≤ 6 →
      gaspNoPrecompServers 4 4 T 1 = if T = 6 then 52 else 17 + 6 * T := fun T h4 h6 ↦ by
    set P : Finset ℕ := if T = 6 then {28} else {24, 28}
    rw [gasp4_band (r := 1) (hi := 27 + 5 * T) P (4 * ·) (by omega) (by omega)
      (fun _ _ ↦ by rw [Nat.div_one, Nat.mod_one, add_zero])
      (fun x hx ↦ by
        dsimp [P] at hx
        split_ifs at hx
        · simp only [Finset.mem_singleton] at hx
          subst hx; exact ⟨by omega, 0, by omega, 3, by omega, rfl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            [exact ⟨by omega, 0, by omega, 2, by omega, rfl⟩;
             exact ⟨by omega, 0, by omega, 3, by omega, rfl⟩])
      (fun n _ _ ↦ ⟨min ((n - 32) / 4) (T - 1), by omega, by omega, by omega⟩)
      (fun t _ ℓ _ ↦ by
        by_cases h1 : 16 + 4 * t + 4 * ℓ ≤ 18 + T
        · exact Or.inl h1
        · by_cases h2 : 32 ≤ 16 + 4 * t + 4 * ℓ
          · exact Or.inr (Or.inr ⟨h2, by omega⟩)
          · right; left; dsimp [P]; split_ifs <;> simp only [Finset.mem_singleton,
              Finset.mem_insert] <;> omega)
      (fun _ _ ↦ by omega)]
    dsimp [P]; split_ifs
    · rw [Finset.card_singleton]; omega
    · rw [Finset.card_pair (by omega)]; omega
  have h41 := hr1 4 (by omega) (by omega); have h44 := hr4 4 (by omega) (by omega)
  have h51 := hr1 5 (by omega) (by omega); have h54 := hr4 5 (by omega) (by omega)
  have h61 := hr1 6 (by omega) (by omega); have h64 := hr4 6 (by omega) (by omega)
  have h42 : gaspNoPrecompServers 4 4 4 2 = 36 :=
    gasp4_mid (T := 4) (r := 2) (a := 24) (b := 25) (c := 28) (d := 29) (hi := 40)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (fun _ hx ↦ by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun n _ _ ↦ ⟨if n < 36 then 0 else if n < 40 then 2 else 3,
        by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩)
      (fun t _ ℓ _ ↦ by rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with
        rfl | rfl | rfl | rfl <;> split_ifs <;> omega) (fun _ _ ↦ by split_ifs <;> omega)
  have h53 : gaspNoPrecompServers 4 4 5 3 = 40 :=
    gasp4_mid (T := 5) (r := 3) (a := 24) (b := 26) (c := 28) (d := 30) (hi := 41)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (fun _ hx ↦ by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun n _ _ ↦ ⟨if n < 37 then 0 else 4, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega⟩)
      (fun t _ ℓ _ ↦ by rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with
        rfl | rfl | rfl | rfl <;> split_ifs <;> omega) (fun _ _ ↦ by split_ifs <;> omega)
  have h63 : gaspNoPrecompServers 4 4 6 3 = 42 :=
    gasp4_mid (T := 6) (r := 3) (a := 25) (b := 26) (c := 28) (d := 30) (hi := 43)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
      (fun _ hx ↦ by rcases hx with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (fun n _ _ ↦ ⟨if n < 38 then 0 else 5, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega⟩)
      (fun t _ ℓ _ ↦ by rcases (by omega : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3) with
        rfl | rfl | rfl | rfl <;> split_ifs <;> omega) (fun _ _ ↦ by split_ifs <;> omega)
  rw [ite_eq_right (by decide : 4 ≠ 6)] at h41
  rw [ite_eq_right (by decide : 5 ≠ 6)] at h51
  rw [ite_eq_left (rfl : 6 = 6)] at h61
  omega

/-- Precomputation ties at `K = L = 4` for `T ∈ {9, 10, 11}` (Section 3.4). -/
theorem example_KL4_precomp_ties_and_T11 :
    (∀ r, 1 ≤ r → r ≤ 4 → gaspPrecompServers 4 4 9 r = 37) ∧
    (∀ r, 1 ≤ r → r ≤ 4 → gaspPrecompServers 4 4 10 r = 38) ∧
    (gaspPrecompServers 4 4 11 1 = 40 ∧ gaspPrecompServers 4 4 11 2 = 39 ∧
      gaspPrecompServers 4 4 11 3 = 39 ∧ gaspPrecompServers 4 4 11 4 = 39) := by
  have h9 : ∀ r, 1 ≤ r → r ≤ 4 → gaspPrecompServers 4 4 9 r = 37 := fun r hr1 hr4 ↦ by
    have h := gaspPrecompServers_posPart_eq (K := 4) (L := 4) (T := 9)
      (by omega) (by omega) (by omega) hr1 (by omega)
    simp only [show (4 + 9 - 1) / 4 = 3 by rfl, show (4 + 9 - 1) % 4 = 0 by rfl] at h; omega
  have h10 : ∀ r, 1 ≤ r → r ≤ 4 → gaspPrecompServers 4 4 10 r = 38 := fun r hr1 hr4 ↦ by
    have h := gaspPrecompServers_posPart_eq (K := 4) (L := 4) (T := 10)
      (by omega) (by omega) (by omega) hr1 (by omega)
    simp only [show (4 + 10 - 1) / 4 = 3 by rfl, show (4 + 10 - 1) % 4 = 1 by rfl] at h; omega
  have h11 : ∀ r, 1 ≤ r → r ≤ 4 → gaspPrecompServers 4 4 11 r = 41 - min r 2 := fun r hr1 hr4 ↦ by
    have h := gaspPrecompServers_posPart_eq (K := 4) (L := 4) (T := 11)
      (by omega) (by omega) (by omega) hr1 (by omega)
    simp only [show (4 + 11 - 1) / 4 = 3 by rfl, show (4 + 11 - 1) % 4 = 2 by rfl] at h; omega
  exact ⟨h9, h10, h11 1 (by omega) (by omega), h11 2 (by omega) (by omega),
    h11 3 (by omega) (by omega), h11 4 (by omega) (by omega)⟩

/-! ### Section 2: Exhaustive `\widehat{N}_{big}^{pre}`, Benchmark `B`, and Crossovers -/

/-- Exact formula for `\widehat{N}_{big}^{pre}` when `2 ≤ min K L` and `T ≤ max K L`
(`\eqref{Eq:GbigNpre_symm}`, Section 6). -/
theorem symmGaspBigPrecompServers_of_le_max {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hm : 2 ≤ min K L) (hTM : T ≤ max K L) :
    symmGaspBigPrecompServers K L T = K * L + max K L + (min K L - 1) * T := by
  by_cases hTm : T ≤ min K L
  · rw [symmGaspBigPrecompServers_of_le_min hK hL hT hm hTm]
    have hmul : (min K L - 1) * T + T = min K L * T := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ min K L)]
    omega
  · wlog hKL : K ≤ L generalizing K L
    · have hc : symmGaspBigPrecompServers K L T = symmGaspBigPrecompServers L K T := by
        rw [symmGaspBigPrecompServers_def, symmGaspBigPrecompServers_def, min_comm]
      rw [hc, this hL hK (by omega) (by omega) (by omega) (le_of_not_ge hKL),
        Nat.mul_comm L K, min_comm L K, max_comm L K]
    rw [min_eq_left hKL] at hm hTm; rw [max_eq_right hKL] at hTM
    rw [symmGaspBigPrecompServers_def, gaspBigPrecompServers_eq hK hL hT,
      gaspBigPrecompServers_eq hL hK hT, ite_eq_right (by omega : L ≠ 1),
      ite_eq_right (by omega : ¬ T ≤ K), ite_eq_right (by omega : K ≠ 1), ite_eq_left hTM]
    have hK_le : K ≤ L * K + K * T + L := by have := Nat.le_mul_of_pos_left K hL; omega
    have hT_le : T ≤ L * K + K * T + L := by have := Nat.le_mul_of_pos_left T hK; omega
    have hK2 : K ≤ 2 * K * L := by
      have := Nat.le_mul_of_pos_right K hL
      have : 2 * K * L = 2 * (K * L) := by ring
      omega
    have hmin_le : L * K + K * T + L - T ≤ 2 * K * L - K + T := by
      zify [hK_le, hT_le, hK2, hK, hTM, show K ≤ T by omega]
      have := mul_nonneg (by omega : (0 : ℤ) ≤ K - 1) (by omega : (0 : ℤ) ≤ L - T)
      linarith [show ((K : ℤ) - 1) * (L - T) = K * L - K * T - L + T by ring]
    have hmul : (K - 1) * T + T = K * T := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hK]
    have hTle : T ≤ K * T := Nat.le_mul_of_pos_left T hK
    rw [min_eq_right hmin_le, min_eq_left hKL, max_eq_right hKL, Nat.mul_comm L K]
    omega

/-- Exhaustive 3-branch closed form for `\widehat{N}_{big}^{pre}` (Section 6). -/
theorem symmGaspBigPrecompServers_eq_exhaustive {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    symmGaspBigPrecompServers K L T =
      if min K L = 1 then 2 * max K L + T - 1
      else if T ≤ max K L then K * L + max K L + (min K L - 1) * T
      else 2 * K * L - max K L + T := by
  split_ifs with hm hTM
  · exact symmGaspBigPrecompServers_of_min_eq_one hK hL hT hm
  · exact symmGaspBigPrecompServers_of_le_max hK hL hT (by omega) hTM
  · exact symmGaspBigPrecompServers_of_max_le hK hL hT (by omega) (by omega)

/-- Benchmark `B` (Section 6): min over `r` and both orientations of `\mathsf{GASP}_r^{pre}`. -/
@[expose] def gaspBenchmark (K L T : ℕ) : ℕ :=
  min (symmGaspSmallPrecompServers K L T) (symmGaspBigPrecompServers K L T)

theorem gaspBenchmark_def (K L T : ℕ) :
    gaspBenchmark K L T =
      min (symmGaspSmallPrecompServers K L T) (symmGaspBigPrecompServers K L T) := rfl

/-- Benchmark `B` when `min K L = 1` (Section 6). -/
theorem gaspBenchmark_of_min_eq_one {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hm : min K L = 1) :
    gaspBenchmark K L T = 2 * max K L + T - 1 := by
  rw [gaspBenchmark_def, comparison_gaspBig_gaspSmall_part1 hK hL hT (Or.inl hm), min_self,
    symmGaspBigPrecompServers_of_min_eq_one hK hL hT hm]

/-- Benchmark `B` at `T = 1` (Section 6). -/
theorem gaspBenchmark_of_T_eq_one {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    gaspBenchmark K L 1 = K * L + max K L + min K L - 1 := by
  rw [gaspBenchmark_def, comparison_gaspBig_gaspSmall_part1 hK hL le_rfl (Or.inr rfl), min_self]
  by_cases hm : min K L = 1
  · rw [symmGaspBigPrecompServers_of_min_eq_one hK hL le_rfl hm,
      show K * L = max K L by rw [← min_mul_max K L, hm, one_mul]]; omega
  · rw [symmGaspBigPrecompServers_of_le_max hK hL le_rfl (by omega) (by omega), mul_one]; omega

/-- Benchmark `B` for `2 ≤ min K L` and `2 ≤ T` (Section 6). -/
theorem gaspBenchmark_of_two_le {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hm : 2 ≤ min K L) (hT : 2 ≤ T) :
    (gaspBenchmark K L T : ℤ) = (K : ℤ) * L +
      min ((K : ℤ) + L + 2 * T - 4 - ((T : ℤ) - 2) / (min K L : ℤ))
        ((K : ℤ) * L - max K L + T) := by
  have h1 : 1 ≤ T := le_trans (by omega) hT
  have hsmall := symmGaspSmallPrecompServers_eq hK hL h1
  have hKL_eq : min (K : ℤ) L * max (K : ℤ) L = (K : ℤ) * L := min_mul_max (K : ℤ) (L : ℤ)
  have hKpL : min (K : ℤ) L + max (K : ℤ) L = (K : ℤ) + L := min_add_max (K : ℤ) (L : ℤ)
  have hdiv_nn : 0 ≤ ((T : ℤ) - 2) / (min K L : ℤ) := Int.ediv_nonneg (by omega) (by omega)
  conv_lhs => rw [gaspBenchmark_def, Nat.cast_min, hsmall]
  by_cases hTM : max K L ≤ T
  · rw [symmGaspBigPrecompServers_of_max_le hK hL h1 hm hTM]
    have hMle : max K L ≤ 2 * K * L := by
      have : max K L ≤ min K L * max K L := Nat.le_mul_of_pos_left _ (by omega)
      rw [min_mul_max] at this
      have : 2 * K * L = 2 * (K * L) := by ring
      omega
    rw [Nat.cast_add, Nat.cast_sub hMle, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max]
    rcases le_total ((K : ℤ) + L + 2 * T - 4 - ((T : ℤ) - 2) / min (K : ℤ) L)
        ((K : ℤ) * L - max (K : ℤ) L + T) with h | h <;>
      [rw [min_eq_left (by linarith), min_eq_left h];
       rw [min_eq_right (by linarith), min_eq_right h]] <;> ring
  · rw [symmGaspBigPrecompServers_of_le_max hK hL h1 hm (by omega), Nat.cast_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ min K L), Nat.cast_one,
      Nat.cast_max, Nat.cast_min]
    by_cases hm2 : min K L = 2
    · have hm2Z : min (K : ℤ) L = 2 := by exact_mod_cast hm2
      have hKL_eq' : (K : ℤ) * L = 2 * max (K : ℤ) L := by rw [← hKL_eq, hm2Z]
      have heq : (K : ℤ) * L - max (K : ℤ) L + T = max (K : ℤ) L + (min (K : ℤ) L - 1) * T := by
        rw [hKL_eq', hm2Z]; ring
      rw [add_assoc (K * L : ℤ) (max (K : ℤ) L), ← heq]
      rcases le_total ((K : ℤ) + L + 2 * T - 4 - ((T : ℤ) - 2) / min (K : ℤ) L)
          ((K : ℤ) * L - max (K : ℤ) L + T) with h | h
      · rw [min_eq_left (by linarith), min_eq_left h]; ring
      · rw [min_eq_right (by linarith), min_eq_right h]
    · have hmin3 : (0 : ℤ) ≤ min (K : ℤ) L - 3 := by rw [← Nat.cast_min]; omega
      have hmin2 : (0 : ℤ) ≤ min (K : ℤ) L - 2 := by rw [← Nat.cast_min]; omega
      have hMT' : (0 : ℤ) ≤ max (K : ℤ) L - T := by rw [← Nat.cast_max]; omega
      have hmul : (min (K : ℤ) L - 3) * 2 ≤ (min (K : ℤ) L - 3) * T :=
        mul_le_mul_of_nonneg_left (by omega : (2 : ℤ) ≤ T) hmin3
      have hm2M : 0 ≤ (min (K : ℤ) L - 2) * (max (K : ℤ) L - T) :=
        mul_nonneg hmin2 hMT'
      have h_ex1 : (min (K : ℤ) L - 1) * T = (min (K : ℤ) L - 3) * T + 2 * T := by ring
      have h_ex2 : (min (K : ℤ) L - 2) * (max (K : ℤ) L - T) =
          min (K : ℤ) L * max (K : ℤ) L - 2 * max (K : ℤ) L - (min (K : ℤ) L - 2) * T := by ring
      have h_ex3 : (min (K : ℤ) L - 2) * T = (min (K : ℤ) L - 3) * T + T := by ring
      have hle1 : (K : ℤ) + L + 2 * T - 4 - ((T : ℤ) - 2) / min (K : ℤ) L ≤
          max (K : ℤ) L + (min (K : ℤ) L - 1) * T := by linarith
      have hle2 : (K : ℤ) + L + 2 * T - 4 - ((T : ℤ) - 2) / min (K : ℤ) L ≤
          (K : ℤ) * L - max (K : ℤ) L + T := by linarith
      rw [add_assoc (K * L : ℤ) (max (K : ℤ) L), min_eq_left (by linarith), min_eq_left hle2]
      ring

/-- Unified formula for `B = gaspBenchmark K L T` for `1 ≤ K, L` and `2 ≤ T` (Section 6). -/
theorem gaspBenchmark_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 2 ≤ T) :
    (gaspBenchmark K L T : ℤ) =
      if min K L = 1 then 2 * (max K L : ℤ) + T - 1
      else (K : ℤ) * L + min ((K : ℤ) + L + 2 * T - 4 - ((T : ℤ) - 2) / (min K L : ℤ))
        ((K : ℤ) * L - max K L + T) := by
  split_ifs with hm
  · have hM1 : 1 ≤ max K L := by omega
    rw [gaspBenchmark_of_min_eq_one hK hL (by omega) hm,
      Nat.cast_sub (by omega : 1 ≤ 2 * max K L + T)]
    push_cast [Nat.cast_max]; rfl
  · exact gaspBenchmark_of_two_le hK hL (by omega) hT

/-- Crossover threshold `t_x = (m - 1)(M - 1) + 1 - ⌊(M - x)/(m - 1)⌋` (Section 6). -/
@[expose] def crossoverThreshold (m M x : ℕ) : ℤ :=
  ((m : ℤ) - 1) * ((M : ℤ) - 1) + 1 - ((M : ℤ) - (x : ℤ)) / ((m : ℤ) - 1)

theorem crossoverThreshold_def (m M x : ℕ) :
    crossoverThreshold m M x =
      ((m : ℤ) - 1) * ((M : ℤ) - 1) + 1 - ((M : ℤ) - (x : ℤ)) / ((m : ℤ) - 1) := rfl

private lemma ediv_lt_shift_pos {m q r a b : ℤ}
    (hm : 2 ≤ m) (hr0 : 0 ≤ r) (hrm : r < m) (hb1 : 1 ≤ b) (hbm : b < m) :
    q * (m - 1) + r < a * (m - 1) + b ↔ q * m + r < a * m + b := by
  rcases lt_trichotomy q a with hq | rfl | hq
  · have := mul_le_mul_of_nonneg_right (by omega : q ≤ a - 1) (by omega : 0 ≤ m - 1)
    have := mul_le_mul_of_nonneg_right (by omega : q ≤ a - 1) (by omega : 0 ≤ m)
    have : (a - 1) * (m - 1) + (m - 1) = a * (m - 1) := by ring
    have : (a - 1) * m + m = a * m := by ring
    constructor <;> intro _ <;> omega
  · constructor <;> intro _ <;> omega
  · have := mul_le_mul_of_nonneg_right (by omega : a + 1 ≤ q) (by omega : 0 ≤ m - 1)
    have := mul_le_mul_of_nonneg_right (by omega : a + 1 ≤ q) (by omega : 0 ≤ m)
    have : (a + 1) * (m - 1) = a * (m - 1) + (m - 1) := by ring
    have : (a + 1) * m = a * m + m := by ring
    constructor <;> intro _ <;> omega

private lemma ediv_gt_shift_pos {m q r a b : ℤ}
    (hm : 2 ≤ m) (hr0 : 0 ≤ r) (hrm : r < m) (hb0 : 0 ≤ b) (hbm : b < m - 1) :
    a * (m - 1) + b < q * (m - 1) + r ↔ a * m + b < q * m + r := by
  rcases lt_trichotomy a q with ha | rfl | ha
  · have := mul_le_mul_of_nonneg_right (by omega : a ≤ q - 1) (by omega : 0 ≤ m - 1)
    have := mul_le_mul_of_nonneg_right (by omega : a ≤ q - 1) (by omega : 0 ≤ m)
    have : (q - 1) * (m - 1) + (m - 1) = q * (m - 1) := by ring
    have : (q - 1) * m + m = q * m := by ring
    constructor <;> intro _ <;> omega
  · constructor <;> intro _ <;> omega
  · have := mul_le_mul_of_nonneg_right (by omega : q + 1 ≤ a) (by omega : 0 ≤ m - 1)
    have := mul_le_mul_of_nonneg_right (by omega : q + 1 ≤ a) (by omega : 0 ≤ m)
    have : (q + 1) * (m - 1) = q * (m - 1) + (m - 1) := by ring
    have : (q + 1) * m = q * m + m := by ring
    constructor <;> intro _ <;> omega

private lemma ediv_crossover_aux {m M T : ℤ} (hm : 2 ≤ m) :
    let t₁ := (m - 1) * (M - 1) + 1 - (M - 1) / (m - 1)
    let t₂ := (m - 1) * (M - 1) + 1 - (M - 2) / (m - 1)
    let f := T - 2 - (T - 2) / m; let A := m * M - 2 * M - m + 2
    (f < A ↔ T < t₁) ∧ (f = A ↔ t₁ ≤ T ∧ T ≤ t₂) ∧ (A < f ↔ t₂ < T) := by
  intro t₁ t₂ f A; set q := (T - 2) / m; set r := (T - 2) % m
  have hqr : q * m + r = T - 2 := by rw [mul_comm]; exact Int.mul_ediv_add_emod (T - 2) m
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega); have hrm : r < m :=
    Int.emod_lt_of_pos _ (by omega)
  have hf : f = q * (m - 1) + r := by dsimp [f]; linarith
  set q₁ := (M - 1) / (m - 1); set r₁ := (M - 1) % (m - 1)
  have hqr1 : q₁ * (m - 1) + r₁ = M - 1 := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod (M - 1) (m - 1)
  have hr10 : 0 ≤ r₁ := Int.emod_nonneg _ (by omega); have hr1m : r₁ < m - 1 :=
    Int.emod_lt_of_pos _ (by omega)
  set k₁ := M - 2 - q₁
  have hA : A = k₁ * (m - 1) + (m - 1 - r₁) := by
    dsimp [A, k₁]; linarith [show (M - 2 - q₁) * (m - 1) =
      (M - 1) * (m - 1) - (m - 1) - q₁ * (m - 1) by ring]
  have ht1 : t₁ - 2 = k₁ * m + (m - 1 - r₁) := by
    dsimp [t₁, k₁]; linarith [hqr1, show (m - 1) * (M - 1) = (M - 2) * m - (M - 1) + m by ring,
      show (M - 2 - q₁) * m = (M - 2) * m - q₁ * (m - 1) - q₁ by ring]
  have hlt_iff : f < A ↔ T < t₁ := by
    rw [hf, hA, show T < t₁ ↔ T - 2 < t₁ - 2 by omega, ← hqr, ht1]
    exact ediv_lt_shift_pos hm hr0 hrm (by omega) (by omega)
  have hgt_iff : A < f ↔ t₂ < T := by
    have ht2 : t₂ - 2 = if r₁ = 0 then (k₁ + 1) * m else k₁ * m + (m - 1 - r₁) := by
      dsimp [t₂]; split_ifs with hr1z
      · rw [show (M - 2) / (m - 1) = q₁ - 1 by
          rw [show M - 2 = (q₁ - 1) * (m - 1) + (m - 2) by linarith,
            Int.add_ediv_of_dvd_left ⟨q₁ - 1, mul_comm _ _⟩, Int.mul_ediv_cancel _ (by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]; ring]; linarith
      · rw [show (M - 2) / (m - 1) = q₁ by
          rw [show M - 2 = q₁ * (m - 1) + (r₁ - 1) by linarith,
            Int.add_ediv_of_dvd_left ⟨q₁, mul_comm _ _⟩, Int.mul_ediv_cancel _ (by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]; ring]; linarith
    rw [hf, hA, show t₂ < T ↔ t₂ - 2 < T - 2 by omega, ← hqr, ht2]; split_ifs with hr1z
    · have := ediv_lt_shift_pos (q := q) hm hr0 hrm (a := k₁ + 1) (b := 1) (by omega) (by omega)
      rw [hr1z, sub_zero, show k₁ * (m - 1) + (m - 1) = (k₁ + 1) * (m - 1) by ring]; omega
    · exact ediv_gt_shift_pos hm hr0 hrm (by omega) (by omega)
  exact ⟨hlt_iff, ⟨fun h ↦ ⟨not_lt.mp (fun h' ↦ by linarith [hlt_iff.mpr h']),
    not_lt.mp (fun h' ↦ by linarith [hgt_iff.mpr h'])⟩,
    fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp (fun h' ↦ by linarith [hgt_iff.mp h']))
      (not_lt.mp (fun h' ↦ by linarith [hlt_iff.mp h']))⟩, hgt_iff⟩

/-- Crossover trichotomy (`iff` form) between `\widehat{N}_{small}^{pre}` and
`\widehat{N}_{big}^{pre}` for `2 ≤ min K L` and `2 ≤ T` (Section 6). -/
theorem gasp_crossover_trichotomy_iff {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hm : 2 ≤ min K L) (hT : 2 ≤ T) :
    let m := min K L; let M := max K L
    let t₁ := crossoverThreshold m M 1; let t₂ := crossoverThreshold m M 2
    (symmGaspSmallPrecompServers K L T < symmGaspBigPrecompServers K L T ↔ (T : ℤ) < t₁) ∧
    (symmGaspSmallPrecompServers K L T = symmGaspBigPrecompServers K L T ↔
      t₁ ≤ (T : ℤ) ∧ (T : ℤ) ≤ t₂) ∧
    (symmGaspBigPrecompServers K L T < symmGaspSmallPrecompServers K L T ↔ t₂ < (T : ℤ)) := by
  intro m M t₁ t₂; have h1 : 1 ≤ T := le_trans (by omega) hT
  have hKL_eq : (m : ℤ) * M = (K : ℤ) * L := by
    rw [← Nat.cast_mul, min_mul_max K L, Nat.cast_mul]
  have hKpL : (m : ℤ) + M = (K : ℤ) + L := by rw [← Nat.cast_add, min_add_max K L, Nat.cast_add]
  have hminZ : min (K : ℤ) L = (m : ℤ) := (Nat.cast_min K L).symm
  have hmaxZ : max (K : ℤ) L = (M : ℤ) := (Nat.cast_max K L).symm
  have hsmall := symmGaspSmallPrecompServers_eq hK hL h1
  have hcore := ediv_crossover_aux (m := (m : ℤ)) (M := (M : ℤ)) (T := (T : ℤ)) (by omega)
  dsimp only at hcore
  have ht_le : t₁ ≤ t₂ := by
    dsimp [t₁, t₂, crossoverThreshold]
    have := Int.ediv_le_ediv (by omega : (0 : ℤ) < (m : ℤ) - 1) (by omega : (M : ℤ) - 2 ≤ M - 1)
    omega
  by_cases hcond : M ≤ T ∨ m = 2
  · have hbig : (symmGaspBigPrecompServers K L T : ℤ) = 2 * (K : ℤ) * L - M + T := by
      have hMle : M ≤ 2 * K * L := by
        have : M ≤ m * M := Nat.le_mul_of_pos_left _ (by omega)
        rw [min_mul_max] at this
        have : 2 * K * L = 2 * (K * L) := by ring
        omega
      by_cases hMT : M ≤ T
      · rw [symmGaspBigPrecompServers_of_max_le hK hL h1 hm hMT, Nat.cast_add, Nat.cast_sub hMle,
          Nat.cast_mul]; push_cast; ring
      · have hm2 : m = 2 := by omega
        have hm2Z : (m : ℤ) = 2 := by exact_mod_cast hm2
        have hKL_eq' : (K : ℤ) * L = 2 * M := by rw [← hKL_eq, hm2Z]
        rw [symmGaspBigPrecompServers_of_le_max hK hL h1 hm (by omega), Nat.cast_add, Nat.cast_add,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ min K L), Nat.cast_one,
          Nat.cast_max, Nat.cast_min, hmaxZ, hminZ, hm2Z]
        linarith [hKL_eq']
    have hdiff_eq : (symmGaspSmallPrecompServers K L T : ℤ) - symmGaspBigPrecompServers K L T =
        ((T : ℤ) - 2 - ((T : ℤ) - 2) / (m : ℤ)) - ((m : ℤ) * M - 2 * M - m + 2) := by
      rw [hsmall, hbig, hminZ]; linarith [hKL_eq, hKpL]
    dsimp only [t₁, t₂, crossoverThreshold]
    push_cast
    rcases hcore with ⟨hc1, hc2, hc3⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hc1, ← Int.ofNat_lt]; omega
    · rw [← hc2, ← Int.ofNat_inj]; omega
    · rw [← hc3, ← Int.ofNat_lt]; omega
  · push Not at hcond; obtain ⟨hTM, hm3⟩ := hcond
    have hbig : (symmGaspBigPrecompServers K L T : ℤ) = (K : ℤ) * L + M + ((m : ℤ) - 1) * T := by
      rw [symmGaspBigPrecompServers_of_le_max hK hL h1 hm (le_of_lt hTM), Nat.cast_add,
        Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ min K L),
        Nat.cast_one, Nat.cast_max, Nat.cast_min, hmaxZ, hminZ]
    have hdiv_nn : 0 ≤ ((T : ℤ) - 2) / (m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
    have hmul1 := mul_le_mul_of_nonneg_left (by omega : (2 : ℤ) ≤ T) (by omega : (0 : ℤ) ≤ m - 3)
    have hm_ge3 : (3 : ℤ) ≤ m := by omega
    have hsmall' : (symmGaspSmallPrecompServers K L T : ℤ) =
        (K : ℤ) * L + m + M + 2 * T - 4 - ((T : ℤ) - 2) / (m : ℤ) := by
      rw [hsmall, hminZ]; linarith [hKpL]
    have hsmall_lt : symmGaspSmallPrecompServers K L T < symmGaspBigPrecompServers K L T := by
      have : (symmGaspSmallPrecompServers K L T : ℤ) < symmGaspBigPrecompServers K L T := by
        linarith [hsmall', hbig, hdiv_nn, hmul1, hm_ge3,
          show ((m : ℤ) - 1) * T = ((m : ℤ) - 3) * T + 2 * T by ring]
      omega
    have hM_lt_t1 : (T : ℤ) < t₁ := by
      dsimp [t₁, crossoverThreshold]; set q₁ := ((M : ℤ) - 1) / ((m : ℤ) - 1)
      set r₁ := ((M : ℤ) - 1) % ((m : ℤ) - 1)
      have hqr1 : q₁ * ((m : ℤ) - 1) + r₁ = M - 1 := by
        rw [mul_comm]; exact Int.mul_ediv_add_emod (M - 1) (m - 1)
      have hq1_nn : 0 ≤ q₁ := Int.ediv_nonneg (by omega : 0 ≤ (M : ℤ) - 1) (by omega)
      have hr1_nn : 0 ≤ r₁ := Int.emod_nonneg _ (by omega)
      have := mul_le_mul_of_nonneg_left (by omega : (2 : ℤ) ≤ m - 1) hq1_nn
      have := mul_le_mul_of_nonneg_right (by omega : (2 : ℤ) ≤ m - 1) (by omega : 0 ≤ (M : ℤ) - 1)
      omega
    omega

/-- Forward crossover trichotomy between `\widehat{N}_{small}^{pre}` and `\widehat{N}_{big}^{pre}`
(Section 6). -/
theorem gasp_crossover_trichotomy {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hm : 2 ≤ min K L) (hT : 2 ≤ T) :
    let m := min K L; let M := max K L
    let t₁ := crossoverThreshold m M 1; let t₂ := crossoverThreshold m M 2
    ((T : ℤ) < t₁ → symmGaspSmallPrecompServers K L T < symmGaspBigPrecompServers K L T) ∧
    ((t₁ ≤ (T : ℤ) ∧ (T : ℤ) ≤ t₂) →
      symmGaspSmallPrecompServers K L T = symmGaspBigPrecompServers K L T) ∧
    (t₂ < (T : ℤ) → symmGaspBigPrecompServers K L T < symmGaspSmallPrecompServers K L T) := by
  have h := gasp_crossover_trichotomy_iff hK hL hm hT; exact ⟨h.1.mpr, h.2.1.mpr, h.2.2.mpr⟩

/-- Square crossover tie thresholds at `K = L = n ≥ 2`: `t₁ = (n - 1)^2` and `t₂ = (n - 1)^2 + 1`
(Section 6). -/
theorem gasp_crossover_square {n : ℕ} (hn : 2 ≤ n) :
    crossoverThreshold n n 1 = ((n : ℤ) - 1) ^ 2 ∧
      crossoverThreshold n n 2 = ((n : ℤ) - 1) ^ 2 + 1 := by
  have h1 : ((n : ℤ) - 1) / ((n : ℤ) - 1) = 1 := Int.ediv_self (by omega)
  have h2 : ((n : ℤ) - 2) / ((n : ℤ) - 1) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [crossoverThreshold_def, crossoverThreshold_def]
  push_cast
  rw [h1, h2]
  constructor <;> ring

/-! ### Section 3: Theorem 11 (`thm:span_vs_gasp`, Section 5.3) -/

/-- For `T ≥ max (max K L) ((crossoverThreshold (min K L) (max K L) 2).toNat + 1)`, the best
`\mathsf{GASP}_r^{pre}` count over all `r` and both orientations is `2KL - M + T`
(`thm:span_vs_gasp` Part 1). -/
theorem gaspBenchmark_largeT_eq {K L T : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hT : max (max K L) ((crossoverThreshold (min K L) (max K L) 2).toNat + 1) ≤ T) :
    gaspBenchmark K L T = 2 * K * L - max K L + T ∧
      (∀ r, 1 ≤ r → r ≤ min K T → 2 * K * L - max K L + T ≤ gaspPrecompServers K L T r) ∧
      (∀ r, 1 ≤ r → r ≤ min L T → 2 * K * L - max K L + T ≤ gaspPrecompServers L K T r) := by
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := by omega
  have hm : 2 ≤ min K L := by omega
  have hTM : max K L ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : 2 ≤ T := le_trans (by omega : 2 ≤ max K L) hTM
  have hT1 : 1 ≤ T := le_trans (by omega) hT2
  have ht2_lt : crossoverThreshold (min K L) (max K L) 2 < (T : ℤ) := by
    have := le_trans (le_max_right _ _) hT; omega
  have hB : gaspBenchmark K L T = 2 * K * L - max K L + T := by
    rw [gaspBenchmark_def,
      min_eq_right (le_of_lt ((gasp_crossover_trichotomy hK1 hL1 hm hT2).2.2 ht2_lt)),
      symmGaspBigPrecompServers_of_max_le hK1 hL1 hT1 hm hTM]
  refine ⟨hB, fun r hr1 hr ↦ ?_, fun r hr1 hr ↦ ?_⟩
  · rw [← hB, gaspBenchmark_def]
    exact le_trans (gaspPrecompServers_orient_min_eq_endpoints hK1 hL1 hT1 hr1 hr le_rfl
      (by omega : 1 ≤ min L T)) (min_le_left _ _)
  · rw [← hB, gaspBenchmark_def]
    exact le_trans (gaspPrecompServers_orient_min_eq_endpoints hK1 hL1 hT1 le_rfl
      (by omega : 1 ≤ min K T) hr1 hr) (min_le_right _ _)

private lemma sigmaUpperBound_gap {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    sigmaUpperBound K L ≤ K * L - max K L ∧
      ((4 ≤ min K L ∨ (min K L = 3 ∧ Even (max K L))) →
        (max K L - 1) * (min K L / 2 - 1) ≤ K * L - max K L - sigmaUpperBound K L ∧
        1 ≤ K * L - max K L - sigmaUpperBound K L) := by
  wlog hKL : K ≤ L generalizing K L
  · have hc : sigmaUpperBound K L = sigmaUpperBound L K := by
      rw [sigmaUpperBound_def, sigmaUpperBound_def, Nat.min_comm]
    rw [hc, min_comm K L, max_comm K L, Nat.mul_comm K L]; exact this hL hK (le_of_not_ge hKL)
  rw [min_eq_left hKL, max_eq_right hKL]
  have hs2 : sigmaUpperBound K L ≤ (L - 1) * ((K + 1) / 2) + K - 1 := by
    rw [sigmaUpperBound_def]; exact min_le_right _ _
  have hs1 : sigmaUpperBound K L ≤ (K - 1) * ((L + 1) / 2) + L - 1 := by
    rw [sigmaUpperBound_def]; exact min_le_left _ _
  have hmul_eq : (L - 1) * ((K + 1) / 2) + (L - 1) * (K / 2) = (L - 1) * K := by
    rw [← mul_add, show (K + 1) / 2 + K / 2 = K by omega]
  have hLK : (L - 1) * K + K = K * L := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.mul_comm]
  have hb1 : 1 ≤ (L - 1) * ((K + 1) / 2) + K := by
    have := Nat.mul_pos (by omega : 0 < L - 1) (by omega : 0 < (K + 1) / 2); omega
  have hgap2 : K * L - L - ((L - 1) * ((K + 1) / 2) + K - 1) = (L - 1) * (K / 2 - 1) := by
    have : (L - 1) * (K / 2 - 1) + (L - 1) = (L - 1) * (K / 2) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega : 1 ≤ K / 2)]
    omega
  have hle : sigmaUpperBound K L ≤ K * L - L := by
    have : L - 1 ≤ (L - 1) * (K / 2) := Nat.le_mul_of_pos_right _ (by omega); omega
  refine ⟨hle, fun hcond ↦ ?_⟩
  rcases hcond with hK4 | ⟨rfl, hL_even⟩
  · have := Nat.mul_pos (by omega : 0 < L - 1) (by omega : 0 < K / 2 - 1); omega
  · rcases hL_even with ⟨k, rfl⟩; rw [show (k + k + 1) / 2 = k by omega] at hs1
    rw [show 3 / 2 - 1 = 0 by rfl, mul_zero]; omega

/-- Explicit (non-existential) form of `thm:span_vs_gasp` for all sufficiently large `T`
(Section 5.3). -/
theorem sigmaUpperBound_vs_gasp {K L T : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hT : max (max K L) ((crossoverThreshold (min K L) (max K L) 2).toNat + 1) ≤ T) :
    gaspBenchmark K L T = 2 * K * L - max K L + T ∧
      (minPrecompServers K L T ≤ K * L + sigmaUpperBound K L + T ∧
        K * L + sigmaUpperBound K L + T ≤ gaspBenchmark K L T) ∧
      ((4 ≤ min K L ∨ (min K L = 3 ∧ Even (max K L))) →
        K * L + sigmaUpperBound K L + T < gaspBenchmark K L T ∧
        (max K L - 1) * (min K L / 2 - 1) ≤ K * L - max K L - sigmaUpperBound K L ∧
        1 ≤ K * L - max K L - sigmaUpperBound K L) := by
  have hB := (gaspBenchmark_largeT_eq hK hL hT).1
  have hT1 : 1 ≤ T := by have := le_trans (le_max_left _ _) hT; omega
  have hspan : minPrecompServers K L T ≤ K * L + sigmaUpperBound K L + T := by
    have := minPrecompServers_le_span (by omega : 1 ≤ K) (by omega : 1 ≤ L) hT1
    have := (span_bounds (by omega : 1 ≤ K) (by omega : 1 ≤ L)).2; omega
  obtain ⟨hle, hstrict⟩ := sigmaUpperBound_gap hK hL
  have hMle : max K L ≤ K * L := by
    have : max K L ≤ min K L * max K L := Nat.le_mul_of_pos_left _ (by omega)
    rw [min_mul_max] at this; omega
  have h2KL : 2 * K * L = K * L + K * L := by ring
  refine ⟨hB, ⟨hspan, by omega⟩, fun hc ↦ ?_⟩
  obtain ⟨hg1, hg2⟩ := hstrict hc; exact ⟨by omega, hg1, hg2⟩

/-- **Theorem 11 (`\label{thm:span_vs_gasp}`)**: For `2 ≤ K, L`, for all sufficiently large `T`,
the best `\mathsf{GASP}_r^{pre}` code uses `2KL - M + T` servers, the span construction matches or
improves upon every `\mathsf{GASP}_r^{pre}` code, and the split pair of `lem:span_bounds` is
strictly better whenever `4 ≤ m` or `m = 3 ∧ Even M` (Section 5.3). -/
theorem span_vs_gasp {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀,
      gaspBenchmark K L T = 2 * K * L - max K L + T ∧
      (∀ r, 1 ≤ r → r ≤ min K T → 2 * K * L - max K L + T ≤ gaspPrecompServers K L T r) ∧
      (∀ r, 1 ≤ r → r ≤ min L T → 2 * K * L - max K L + T ≤ gaspPrecompServers L K T r) ∧
      (minPrecompServers K L T ≤ K * L + sigmaUpperBound K L + T ∧
        K * L + sigmaUpperBound K L + T ≤ gaspBenchmark K L T) ∧
      ((4 ≤ min K L ∨ (min K L = 3 ∧ Even (max K L))) →
        K * L + sigmaUpperBound K L + T < gaspBenchmark K L T ∧
        (max K L - 1) * (min K L / 2 - 1) ≤ K * L - max K L - sigmaUpperBound K L ∧
        1 ≤ K * L - max K L - sigmaUpperBound K L) := by
  refine ⟨max (max K L) ((crossoverThreshold (min K L) (max K L) 2).toNat + 1), fun T hT ↦ ?_⟩
  have h1 := gaspBenchmark_largeT_eq hK hL hT; have h2 := sigmaUpperBound_vs_gasp hK hL hT
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.1, h2.2.2⟩

/-- For large `T`, a common-interval $\mathsf{GRASP}$ code with span `s` uses fewer servers than
benchmark `B` iff `s < K * L - max K L` (Table 2, `tab:comparison`). -/
theorem commonInterval_lt_benchmark_iff {K L T s : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hT : max (max K L) ((crossoverThreshold (min K L) (max K L) 2).toNat + 1) ≤ T) :
    K * L + T + s < gaspBenchmark K L T ↔ s < K * L - max K L := by
  have hB := (gaspBenchmark_largeT_eq hK hL hT).1
  have hMle : max K L ≤ K * L := by
    have : max K L ≤ min K L * max K L := Nat.le_mul_of_pos_left _ (by omega)
    rwa [min_mul_max] at this
  have h2KL : 2 * K * L = K * L + K * L := by ring
  omega

/-- For `4 ≤ min K L` or `(min K L = 3 ∧ Even (max K L))` and large `T`, the least-span
common-interval $\mathsf{GRASP}$ pair strictly beats benchmark `B` (Table 2, `tab:comparison`). -/
theorem minSpan_vs_gasp {K L T : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (hT : max (max K L) ((crossoverThreshold (min K L) (max K L) 2).toNat + 1) ≤ T)
    (hc : 4 ≤ min K L ∨ (min K L = 3 ∧ Even (max K L))) :
    minSpan K L < K * L - max K L ∧ K * L + minSpan K L + T < gaspBenchmark K L T := by
  have hspan := (span_bounds (by omega : 1 ≤ K) (by omega : 1 ≤ L)).2
  obtain ⟨hlt, _, hgap⟩ := (sigmaUpperBound_vs_gasp hK hL hT).2.2 hc
  exact ⟨by omega, by omega⟩

/-! ### Section 4: Split GRASP Thresholds & Table 2 (`sec:comparison`, `tab:comparison`) -/

private lemma graspSplit_min_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    min (b - 1 + (a - 1) * ((b + 1) / 2)) (a - 1 + (b - 1) * ((a + 1) / 2)) =
      if Even a then (a * b + a - 2) / 2
      else if Even b then ((a + 1) * b - 2) / 2 else ((a + 1) * (b + 1) - 4) / 2 := by
  rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases Nat.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hj_le : j' ≤ k' := by omega
    rw [ite_eq_left ⟨j' + 1, rfl⟩, show (j' + 1 + (j' + 1) + 1) / 2 = j' + 1 by omega,
      show (k' + 1 + (k' + 1) + 1) / 2 = k' + 1 by omega,
      show k' + 1 + (k' + 1) - 1 = 2 * k' + 1 by omega,
      show j' + 1 + (j' + 1) - 1 = 2 * j' + 1 by omega,
      show (j' + 1 + (j' + 1)) * (k' + 1 + (k' + 1)) + (j' + 1 + (j' + 1)) - 2 =
        2 * (2 * j' * k' + 3 * j' + 2 * k' + 2) by
          rw [show (j' + 1 + (j' + 1)) * (k' + 1 + (k' + 1)) + (j' + 1 + (j' + 1)) =
            2 * (2 * j' * k' + 3 * j' + 2 * k' + 2) + 2 by ring, Nat.add_sub_cancel],
      show 2 * k' + 1 + (2 * j' + 1) * (k' + 1) = 2 * j' * k' + 2 * j' + 3 * k' + 2 by ring,
      show 2 * j' + 1 + (2 * k' + 1) * (j' + 1) = 2 * j' * k' + 3 * j' + 2 * k' + 2 by ring,
      Nat.mul_div_right _ (by omega), min_eq_right (by omega)]
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [ite_eq_left ⟨j' + 1, rfl⟩, show (j' + 1 + (j' + 1) + 1) / 2 = j' + 1 by omega,
      show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show 2 * k + 1 - 1 = 2 * k by omega, show j' + 1 + (j' + 1) - 1 = 2 * j' + 1 by omega,
      show (j' + 1 + (j' + 1)) * (2 * k + 1) + (j' + 1 + (j' + 1)) - 2 =
        2 * (2 * j' * k + 2 * j' + 2 * k + 1) by
          rw [show (j' + 1 + (j' + 1)) * (2 * k + 1) + (j' + 1 + (j' + 1)) =
            2 * (2 * j' * k + 2 * j' + 2 * k + 1) + 2 by ring, Nat.add_sub_cancel],
      show 2 * k + (2 * j' + 1) * (k + 1) = 2 * j' * k + 2 * j' + 3 * k + 1 by ring,
      show 2 * j' + 1 + 2 * k * (j' + 1) = 2 * j' * k + 2 * j' + 2 * k + 1 by ring,
      Nat.mul_div_right _ (by omega), min_eq_right (by omega)]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have ho : ¬ Even (2 * j + 1) := by intro ⟨r, hr⟩; omega
    rw [ite_eq_right ho, ite_eq_left ⟨k' + 1, rfl⟩,
      show (2 * j + 1 + 1) / 2 = j + 1 by omega,
      show (k' + 1 + (k' + 1) + 1) / 2 = k' + 1 by omega,
      show k' + 1 + (k' + 1) - 1 = 2 * k' + 1 by omega, show 2 * j + 1 - 1 = 2 * j by omega,
      show (2 * j + 1 + 1) * (k' + 1 + (k' + 1)) - 2 =
        2 * (2 * j * k' + 2 * j + 2 * k' + 1) by
          rw [show (2 * j + 1 + 1) * (k' + 1 + (k' + 1)) =
            2 * (2 * j * k' + 2 * j + 2 * k' + 1) + 2 by ring, Nat.add_sub_cancel],
      show 2 * k' + 1 + 2 * j * (k' + 1) = 2 * j * k' + 2 * j + 2 * k' + 1 by ring,
      show 2 * j + (2 * k' + 1) * (j + 1) = 2 * j * k' + 3 * j + 2 * k' + 1 by ring,
      Nat.mul_div_right _ (by omega), min_eq_left (by omega)]
  · have ho1 : ¬ Even (2 * j + 1) := by intro ⟨r, hr⟩; omega
    have ho2 : ¬ Even (2 * k + 1) := by intro ⟨r, hr⟩; omega
    rw [ite_eq_right ho1, ite_eq_right ho2,
      show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show 2 * k + 1 - 1 = 2 * k by omega, show 2 * j + 1 - 1 = 2 * j by omega,
      show (2 * j + 1 + 1) * (2 * k + 1 + 1) - 4 = 2 * (2 * j * k + 2 * j + 2 * k) by
        rw [show (2 * j + 1 + 1) * (2 * k + 1 + 1) =
          2 * (2 * j * k + 2 * j + 2 * k) + 4 by ring, Nat.add_sub_cancel],
      show 2 * k + 2 * j * (k + 1) = 2 * j * k + 2 * j + 2 * k by ring,
      show 2 * j + 2 * k * (j + 1) = 2 * j * k + 2 * j + 2 * k by ring,
      Nat.mul_div_right _ (by omega), min_self]

/-- Closed-form split $\mathsf{GRASP}$ count matching Table 2 (`tab:comparison`, Section 6). -/
theorem graspSplit_table_formula {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    let m := min K L; let M := max K L
    let s := if Even m then (m * M + m - 2) / 2
      else if Even M then ((m + 1) * M - 2) / 2
      else ((m + 1) * (M + 1) - 4) / 2
    graspSplitPrecompServers K L T = K * L + T + min (M - 1 + (m - 1) * T) s := by
  have haux : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      min (b - 1 + (a - 1) * min T ((b + 1) / 2)) (a - 1 + (b - 1) * min T ((a + 1) / 2)) =
        min (b - 1 + (a - 1) * T) (if Even a then (a * b + a - 2) / 2
          else if Even b then ((a + 1) * b - 2) / 2 else ((a + 1) * (b + 1) - 4) / 2) := by
    intro a b ha hab
    have hsp : ∀ c x y : ℕ, c - 1 + (x - 1) * min T y =
        min (c - 1 + (x - 1) * T) (c - 1 + (x - 1) * y) := fun c x y ↦ by
      rcases le_total T y with h | h <;>
        [rw [min_eq_left h, min_eq_left (by have := Nat.mul_le_mul_left (x - 1) h; omega)];
         rw [min_eq_right h, min_eq_right (by have := Nat.mul_le_mul_left (x - 1) h; omega)]]
    have hTle : b - 1 + (a - 1) * T ≤ a - 1 + (b - 1) * T := by
      have h1 := Nat.mul_le_mul_left (b - a) hT
      zify [ha, hab, hT, show 1 ≤ b by omega] at h1 ⊢
      linarith
    rw [hsp, hsp, ← graspSplit_min_eq ha hab]; omega
  rw [graspSplitPrecompServers_eq hK hL hT]
  rcases le_total K L with hKL | hLK
  · rw [min_eq_left hKL, max_eq_right hKL]
    exact congrArg (K * L + T + ·) (haux hK hKL)
  · rw [min_eq_right hLK, max_eq_left hLK, Nat.min_comm]
    exact congrArg (K * L + T + ·) (haux hL hLK)

private lemma square_split_params_even (k : ℕ) :
    let n : ℕ := 2 * k + 4
    let s : ℕ := (n * n + n - 2) / 2
    let T_crit : ℕ := n ^ 2 / 2 - n + 3
    let j : ℕ := (n - 1) / 2
    (T_crit : ℤ) - 2 = (j : ℤ) * n + 1 ∧ (s : ℤ) - 2 * n + 4 = (j : ℤ) * (n - 1) + 2 ∧
      1 ≤ j ∧ T_crit ≤ (n - 1) ^ 2 ∧ n ≤ (n - 1) ^ 2 ∧
      (∀ T, j + 2 ≤ T → s < n - 1 + (n - 1) * T) ∧
      n * n - n - s = (n - 1) * (n - 2) / 2 ∧ 1 ≤ (n - 1) * (n - 2) / 2 := by
  intro n s T_crit j
  have hs : s = 2 * k * k + 9 * k + 9 := by
    dsimp [s, n]
    rw [show (2 * k + 4) * (2 * k + 4) + (2 * k + 4) =
      2 * (2 * k * k + 9 * k + 9) + 2 by ring, Nat.add_sub_cancel,
      Nat.mul_div_right _ (by omega)]
  have htc : T_crit = 2 * k * k + 6 * k + 7 := by
    dsimp [T_crit, n]
    rw [show (2 * k + 4) ^ 2 = 2 * (2 * k * k + 8 * k + 8) by ring,
      Nat.mul_div_right _ (by omega)]
    omega
  have hj : j = k + 1 := by dsimp [j, n]; omega
  have hsq : (n - 1) ^ 2 = 4 * k * k + 12 * k + 9 := by dsimp [n]; ring
  have hsav : (n - 1) * (n - 2) / 2 = 2 * k * k + 5 * k + 3 := by
    dsimp [n]
    rw [show 2 * k + 4 - 2 = 2 * k + 2 by omega,
      show (2 * k + 3) * (2 * k + 2) = 2 * (2 * k * k + 5 * k + 3) by ring,
      Nat.mul_div_right _ (by omega)]
  have h4k : 4 * k * k = 2 * k * k + 2 * k * k := by ring
  refine ⟨?_, ?_, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · have hN : T_crit = j * n + 3 := by rw [htc, hj]; dsimp [n]; ring
    zify at hN; omega
  · have hN : s + 4 = 2 * n + j * (n - 1) + 2 := by rw [hs, hj]; dsimp [n]; ring
    zify [show 1 ≤ n by dsimp [n]; omega] at hN; omega
  · intro T hT
    have hm := Nat.mul_le_mul_left (n - 1) hT
    have hmul : (n - 1) * (j + 2) = 2 * k * k + 9 * k + 9 := by dsimp [n]; rw [hj]; ring
    dsimp [n] at hm hmul ⊢; omega
  · rw [hs, hsav]; dsimp [n]
    have hnsq : (2 * k + 4) * (2 * k + 4) = 4 * k * k + 16 * k + 16 := by ring
    omega

private lemma square_split_params_odd (k : ℕ) :
    let n : ℕ := 2 * k + 5
    let s : ℕ := ((n + 1) * (n + 1) - 4) / 2
    let T_crit : ℕ := n * (n - 1) / 2 + 3
    let j : ℕ := (n - 1) / 2
    (T_crit : ℤ) - 2 = (j : ℤ) * n + 1 ∧ (s : ℤ) - 2 * n + 4 = (j : ℤ) * (n - 1) + 2 ∧
      1 ≤ j ∧ T_crit ≤ (n - 1) ^ 2 ∧ n ≤ (n - 1) ^ 2 ∧
      (∀ T, j + 2 ≤ T → s < n - 1 + (n - 1) * T) ∧
      n * n - n - s = (n - 1) * (n - 3) / 2 ∧ 1 ≤ (n - 1) * (n - 3) / 2 := by
  intro n s T_crit j
  have hs : s = 2 * k * k + 12 * k + 16 := by
    dsimp [s, n]
    rw [show (2 * k + 5 + 1) * (2 * k + 5 + 1) =
      2 * (2 * k * k + 12 * k + 16) + 4 by ring, Nat.add_sub_cancel,
      Nat.mul_div_right _ (by omega)]
  have htc : T_crit = 2 * k * k + 9 * k + 13 := by
    dsimp [T_crit, n]
    rw [show (2 * k + 5) * (2 * k + 4) = 2 * (2 * k * k + 9 * k + 10) by ring,
      Nat.mul_div_right _ (by omega)]
  have hj : j = k + 2 := by dsimp [j, n]; omega
  have hsq : (n - 1) ^ 2 = 4 * k * k + 16 * k + 16 := by dsimp [n]; ring
  have hsav : (n - 1) * (n - 3) / 2 = 2 * k * k + 6 * k + 4 := by
    dsimp [n]
    rw [show 2 * k + 5 - 3 = 2 * k + 2 by omega,
      show (2 * k + 4) * (2 * k + 2) = 2 * (2 * k * k + 6 * k + 4) by ring,
      Nat.mul_div_right _ (by omega)]
  have h4k : 4 * k * k = 2 * k * k + 2 * k * k := by ring
  refine ⟨?_, ?_, by omega, by omega, by omega, ?_, ?_, by omega⟩
  · have hN : T_crit = j * n + 3 := by rw [htc, hj]; dsimp [n]; ring
    zify at hN; omega
  · have hN : s + 4 = 2 * n + j * (n - 1) + 2 := by rw [hs, hj]; dsimp [n]; ring
    zify [show 1 ≤ n by dsimp [n]; omega] at hN; omega
  · intro T hT
    have hm := Nat.mul_le_mul_left (n - 1) hT
    have hmul : (n - 1) * (j + 2) = 2 * k * k + 12 * k + 16 := by dsimp [n]; rw [hj]; ring
    dsimp [n] at hm hmul ⊢; omega
  · rw [hs, hsav]; dsimp [n]
    have hnsq : (2 * k + 5) * (2 * k + 5) = 4 * k * k + 20 * k + 25 := by ring
    omega

private lemma square_split_params {n : ℕ} (hn : 4 ≤ n) :
    let s : ℕ := if Even n then (n * n + n - 2) / 2 else ((n + 1) * (n + 1) - 4) / 2
    let T_crit : ℕ := if Even n then n ^ 2 / 2 - n + 3 else n * (n - 1) / 2 + 3
    let j : ℕ := (n - 1) / 2
    (T_crit : ℤ) - 2 = (j : ℤ) * n + 1 ∧ (s : ℤ) - 2 * n + 4 = (j : ℤ) * (n - 1) + 2 ∧
      1 ≤ j ∧ T_crit ≤ (n - 1) ^ 2 ∧ n ≤ (n - 1) ^ 2 ∧
      (∀ T, j + 2 ≤ T → s < n - 1 + (n - 1) * T) ∧
      (Even n → n * n - n - s = (n - 1) * (n - 2) / 2 ∧ 1 ≤ (n - 1) * (n - 2) / 2) ∧
      (¬ Even n → n * n - n - s = (n - 1) * (n - 3) / 2 ∧ 1 ≤ (n - 1) * (n - 3) / 2) := by
  dsimp only
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hn_eq : k' + 2 + (k' + 2) = 2 * k' + 4 := by ring
    have he : Even (2 * k' + 4) := ⟨k' + 2, by ring⟩
    simp only [hn_eq, ite_eq_left he]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := square_split_params_even k'
    exact ⟨h1, h2, h3, h4, h5, h6, fun _ ↦ ⟨h7, h8⟩, fun h ↦ absurd he h⟩
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hn5 : 2 * (k' + 2) + 1 = 2 * k' + 5 := by ring
    have ho : ¬ Even (2 * k' + 5) := by intro ⟨r, hr⟩; omega
    simp only [hn5, ho, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := square_split_params_odd k'
    exact ⟨h1, h2, h3, h4, h5, h6, False.elim, fun _ ↦ ⟨h7, h8⟩⟩

/-- Quadratic server savings of split $\mathsf{GRASP}$ for `K = L = n ≥ 4` and `(n - 1)^2 ≤ T`
(Section 5). -/
theorem graspSplit_square_savings {n T : ℕ} (hn : 4 ≤ n) (hT : (n - 1) ^ 2 ≤ T) :
    gaspBenchmark n n T - graspSplitPrecompServers n n T =
      if Even n then (n - 1) * (n - 2) / 2 else (n - 1) * (n - 3) / 2 := by
  obtain ⟨_, _, _, _, hn_sq, hs_lt, hEv, hOd⟩ := square_split_params hn
  have hn1 : 1 ≤ n := by omega
  have hT1 : 1 ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have ht1_le : crossoverThreshold n n 1 ≤ (T : ℤ) := by
    rw [(gasp_crossover_square (by omega : 2 ≤ n)).1]; exact_mod_cast hT
  have hB : gaspBenchmark n n T = 2 * n * n - n + T := by
    rw [gaspBenchmark_def]
    rcases le_or_gt (T : ℤ) (crossoverThreshold n n 2) with hle | hgt
    · have ht := (gasp_crossover_trichotomy hn1 hn1 (by omega) hT2).2.1
      rw [min_self, max_self] at ht
      rw [ht ⟨ht1_le, hle⟩, min_self]
      have hM := symmGaspBigPrecompServers_of_max_le hn1 hn1 hT1 (by omega)
        (by rw [max_self]; omega)
      rw [max_self] at hM; exact hM
    · have ht := (gasp_crossover_trichotomy hn1 hn1 (by omega) hT2).2.2
      rw [min_self, max_self] at ht
      rw [min_eq_right (le_of_lt (ht hgt))]
      have hM := symmGaspBigPrecompServers_of_max_le hn1 hn1 hT1 (by omega)
        (by rw [max_self]; omega)
      rw [max_self] at hM; exact hM
  have hS0 := graspSplit_table_formula hn1 hn1 hT1
  dsimp only at hS0
  rw [min_self, max_self] at hS0
  have hS : graspSplitPrecompServers n n T = n * n + T + min (n - 1 + (n - 1) * T)
      (if Even n then (n * n + n - 2) / 2 else ((n + 1) * (n + 1) - 4) / 2) := by
    rw [hS0]
    by_cases he : Even n <;> simp only [he, ↓reduceIte]
  have hn2 : n ≤ n * n := Nat.le_mul_self n
  rw [hB, hS, min_eq_right (le_of_lt (hs_lt T (by omega)))]
  have h2nn : 2 * n * n = n * n + n * n := by ring
  by_cases he : Even n
  · have ⟨h_ev, _⟩ := hEv he
    simp only [he, ↓reduceIte] at h_ev ⊢
    rw [← h_ev]
    omega
  · have ⟨h_od, _⟩ := hOd he
    simp only [he, ↓reduceIte] at h_od ⊢
    rw [← h_od]
    omega

private lemma graspSplit_square_lt_one {n : ℕ} (hn : 4 ≤ n) :
    let T_crit := if Even n then n ^ 2 / 2 - n + 3 else n * (n - 1) / 2 + 3
    let s := if Even n then (n * n + n - 2) / 2 else ((n + 1) * (n + 1) - 4) / 2
    n * n + 1 + min (n - 1 + (n - 1) * 1) s < gaspBenchmark n n 1 ↔ T_crit ≤ 1 := by
  intro T_crit s
  obtain ⟨hTc_eq, hs_eq, hj1, _⟩ := square_split_params hn
  have hn1 : 1 ≤ n := by omega
  rw [gaspBenchmark_of_T_eq_one hn1 hn1, min_self, max_self]
  have hjZ : (1 : ℤ) ≤ (((n - 1) / 2 : ℕ) : ℤ) := Int.ofNat_le.mpr hj1
  have hjn1 := mul_le_mul_of_nonneg_left (by omega : (3 : ℤ) ≤ (n : ℤ) - 1)
    (by omega : (0 : ℤ) ≤ (((n - 1) / 2 : ℕ) : ℤ))
  have hjn := mul_le_mul_of_nonneg_left (by omega : (4 : ℤ) ≤ (n : ℤ))
    (by omega : (0 : ℤ) ≤ (((n - 1) / 2 : ℕ) : ℤ))
  have hs_ge : 2 * n - 2 ≤ s := by
    have : (2 * (n : ℤ) - 2) ≤ (s : ℤ) := by linarith [hs_eq, hjn1, hjZ]
    omega
  have hTc_ge : 2 ≤ T_crit := by
    have : (2 : ℤ) ≤ (T_crit : ℤ) := by linarith [hTc_eq, hjn, hjZ]
    omega
  omega

private lemma graspSplit_square_lt_mid {n T : ℕ} (hn : 4 ≤ n) (hT2 : 2 ≤ T)
    (hTlt : T < (n - 1) ^ 2) :
    let T_crit := if Even n then n ^ 2 / 2 - n + 3 else n * (n - 1) / 2 + 3
    let s := if Even n then (n * n + n - 2) / 2 else ((n + 1) * (n + 1) - 4) / 2
    n * n + T + min (n - 1 + (n - 1) * T) s < gaspBenchmark n n T ↔ T_crit ≤ T := by
  intro T_crit s
  obtain ⟨hTc_eq, hs_eq, hj1, _, _, hs_lt, _⟩ := square_split_params hn
  have hn1 : 1 ≤ n := by omega
  have hT : 1 ≤ T := by omega
  have hT_lt : (T : ℤ) < crossoverThreshold n n 1 := by
    rw [(gasp_crossover_square (by omega : 2 ≤ n)).1]; exact_mod_cast hTlt
  have hB : gaspBenchmark n n T = symmGaspSmallPrecompServers n n T := by
    have ht := (gasp_crossover_trichotomy hn1 hn1 (by omega) hT2).1
    rw [min_self, max_self] at ht
    rw [gaspBenchmark_def, min_eq_left (le_of_lt (ht hT_lt))]
  have hsmall := symmGaspSmallPrecompServers_eq hn1 hn1 hT
  rw [min_self] at hsmall
  rw [hB]
  set q := ((T : ℤ) - 2) / (n : ℤ)
  set r := ((T : ℤ) - 2) % (n : ℤ)
  have hqr : q * n + r = (T : ℤ) - 2 := by
    rw [mul_comm]; exact Int.mul_ediv_add_emod ((T : ℤ) - 2) (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrn : r < n := Int.emod_lt_of_pos _ (by omega)
  by_cases hlin : n - 1 + (n - 1) * T ≤ s
  · have hT_sm : T ≤ (n - 1) / 2 + 1 := by
      by_contra hc; exact absurd hlin (not_le_of_gt (hs_lt T (by omega)))
    have hq0 : q = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (by omega : (2 : ℤ) ≤ T) (by omega : (0 : ℤ) ≤ n - 2)
    have hcmp : (symmGaspSmallPrecompServers n n T : ℤ) ≤
        n * n + T + (n - 1 + (n - 1) * T) := by
      rw [hsmall, hq0]
      linarith [show ((n : ℤ) - 1) * T = ((n : ℤ) - 2) * T + T by ring]
    have hmul_cast : (((n - 1) * T : ℕ) : ℤ) = ((n : ℤ) - 1) * T := by
      rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
    have hj4 : (((n - 1) / 2 : ℕ) : ℤ) * 4 ≤ (((n - 1) / 2 : ℕ) : ℤ) * n :=
      mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hn) (by omega)
    have hTc_gt : T < T_crit := by
      clear hB hsmall hqr hcmp hmul_cast hs_eq hs_lt hlin
      omega
    rw [min_eq_left hlin]
    have hnot : ¬ (n * n + T + (n - 1 + (n - 1) * T) < symmGaspSmallPrecompServers n n T) := by
      zify [hn1]; linarith [hcmp, hmul_cast]
    exact iff_of_false hnot (by omega)
  · have hmin := min_eq_right (le_of_not_ge hlin)
    have hshift := ediv_lt_shift_pos (m := (n : ℤ)) (q := q) (r := r)
      (a := (((n - 1) / 2 : ℕ) : ℤ)) (b := 1) (by omega) hr0 hrn le_rfl (by omega)
    have hs_diff : (symmGaspSmallPrecompServers n n T : ℤ) -
        ((n * n + T + s : ℕ) : ℤ) = (q * (n - 1) + r) - (((n - 1) / 2 : ℕ) : ℤ) * (n - 1) := by
      rw [hsmall, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      linarith [hqr, hs_eq, show q * ((n : ℤ) - 1) = q * n - q by ring]
    rw [hmin]
    clear hs_eq hs_lt hT_lt hB hsmall hlin hmin
    omega

/-- Sharp crossover threshold `T_crit` for split $\mathsf{GRASP}$ on `K = L = n ≥ 4`
(Section 5 & Table 2). -/
theorem graspSplit_square_lt_benchmark {n T : ℕ} (hn : 4 ≤ n) (hT : 1 ≤ T) :
    let T_crit := if Even n then n ^ 2 / 2 - n + 3 else n * (n - 1) / 2 + 3
    graspSplitPrecompServers n n T < gaspBenchmark n n T ↔ T_crit ≤ T := by
  intro T_crit
  have hn1 : 1 ≤ n := by omega
  have hS0 := graspSplit_table_formula hn1 hn1 hT
  dsimp only at hS0; rw [min_self, max_self] at hS0
  have hS : graspSplitPrecompServers n n T = n * n + T + min (n - 1 + (n - 1) * T)
      (if Even n then (n * n + n - 2) / 2 else ((n + 1) * (n + 1) - 4) / 2) := by
    rw [hS0]
    by_cases he : Even n <;> simp only [he, ↓reduceIte]
  clear hS0
  by_cases hT1 : T = 1
  · subst hT1; rw [hS]; exact graspSplit_square_lt_one hn
  · by_cases hTsq : (n - 1) ^ 2 ≤ T
    · obtain ⟨_, _, _, hTc_sq, _, _, hEv, hOd⟩ := square_split_params hn
      have hsav := graspSplit_square_savings hn hTsq
      by_cases he : Even n
      · have := (hEv he).2; rw [ite_eq_left he] at hsav; omega
      · have := (hOd he).2; rw [ite_eq_right he] at hsav; omega
    · rw [hS]; exact graspSplit_square_lt_mid hn (by omega) (by omega)

/-- Split $\mathsf{GRASP}$ never beats benchmark `B` when `min K L = 2` or
`(min K L = 3 ∧ Odd (max K L))` (Section 5 & Table 2). -/
theorem graspSplit_not_better_small {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hcase : min K L = 2 ∨ (min K L = 3 ∧ Odd (max K L))) :
    gaspBenchmark K L T ≤ graspSplitPrecompServers K L T := by
  rw [gaspBenchmark_def]
  refine le_trans (min_le_right _ _) ?_
  have hS := graspSplit_table_formula hK hL hT
  dsimp only at hS
  rw [hS]
  set m := min K L
  set M := max K L
  have hKL_eq : m * M = K * L := min_mul_max K L
  have hm2 : 2 ≤ m := by rcases hcase with h | ⟨h, _⟩ <;> omega
  have h2KL : 2 * K * L = 2 * (K * L) := by ring
  rcases hcase with hm | ⟨hm, hM_odd⟩
  · rw [ite_eq_left (by rw [hm]; exact ⟨1, rfl⟩),
      show (m * M + m - 2) / 2 = M by rw [hm]; omega,
      min_eq_right (by rw [hm]; omega)]
    by_cases hTM : T ≤ M
    · rw [symmGaspBigPrecompServers_of_le_max hK hL hT hm2 hTM,
        show min K L = m from rfl, show max K L = M from rfl, hm]
      omega
    · rw [symmGaspBigPrecompServers_of_max_le hK hL hT hm2 (by omega), h2KL, ← hKL_eq,
        show max K L = M from rfl, hm]
      omega
  · have hm_odd : ¬ Even m := by intro ⟨r, hr⟩; omega
    rw [ite_eq_right hm_odd, ite_eq_right (Nat.not_even_iff_odd.mpr hM_odd),
      show ((m + 1) * (M + 1) - 4) / 2 = 2 * M by rw [hm]; omega]
    by_cases hTM : T ≤ M
    · rw [symmGaspBigPrecompServers_of_le_max hK hL hT hm2 hTM,
        show min K L = m from rfl, show max K L = M from rfl, ← hKL_eq, hm]
      have hmin_le : min (M - 1 + 2 * T) (2 * M) ≤ M - 1 + 2 * T := min_le_left _ _
      omega
    · rw [symmGaspBigPrecompServers_of_max_le hK hL hT hm2 (by omega), h2KL, ← hKL_eq,
        show max K L = M from rfl, hm, min_eq_right (by omega : 2 * M ≤ M - 1 + 2 * T)]
      omega

/-- Table 2 (`CAT`): `gaspBenchmark K L T + 2 ≤ K * L + K + L + 2 * T - 2` when `2 ≤ T ≤ L ≤ K`. -/
theorem cat_ge_benchmark_add_two {K L T : ℕ} (hT : 2 ≤ T) (hTL : T ≤ L) (hLK : L ≤ K) :
    gaspBenchmark K L T + 2 ≤ K * L + K + L + 2 * T - 2 := by
  have hsmall := symmGaspSmallPrecompServers_eq (by omega : 1 ≤ K) (by omega : 1 ≤ L)
    (by omega : 1 ≤ T)
  rw [← Nat.cast_mul] at hsmall
  have := Int.ediv_nonneg (by omega : 0 ≤ (T : ℤ) - 2) (by omega : 0 ≤ (min K L : ℤ))
  have : gaspBenchmark K L T ≤ symmGaspSmallPrecompServers K L T := by
    rw [gaspBenchmark_def]; exact min_le_left _ _
  omega

/-- Table 2 (`\PG`, shortened, `main.tex:981`): `gaspBenchmark K L T ≤ K * L + min ...` holds
for `2 ≤ K, 2 ≤ L` and `1 ≤ T`; at `min K L = 1`, the literal Table 2 inequality can fail (see
`pg_ge_benchmark_counterexample_152`). -/
theorem pg_ge_benchmark {K L T : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) (hT : 1 ≤ T) :
    let ε := if Odd K ∧ Odd L then 1 else 0
    gaspBenchmark K L T ≤ K * L +
      min (max K L + min K L * T - 1) ((K * L + ε * min K L) / 2 + 2 * T - 1 - ε) := by
  intro ε
  have hK1 : 1 ≤ K := by omega
  have hL1 : 1 ≤ L := by omega
  set m := min K L
  set M := max K L
  have hm2 : 2 ≤ m := by omega
  have hKL_eq : m * M = K * L := min_mul_max K L
  have hKpL : m + M = K + L := min_add_max K L
  have h2KL : 2 * K * L = 2 * (K * L) := by ring
  have hB1 : gaspBenchmark K L T ≤ K * L + (M + m * T - 1) := by
    rw [gaspBenchmark_def]
    refine le_trans (min_le_right _ _) ?_
    have : (m - 1) * T + T = m * T := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    by_cases hTM : T ≤ M
    · rw [symmGaspBigPrecompServers_of_le_max hK1 hL1 hT hm2 hTM,
        show min K L = m from rfl, show max K L = M from rfl]
      omega
    · rw [symmGaspBigPrecompServers_of_max_le hK1 hL1 hT hm2 (by omega), h2KL, ← hKL_eq,
        show max K L = M from rfl]
      have := Nat.mul_le_mul_left (m - 1) (by omega : M + 1 ≤ T)
      have hmul_exp : (m - 1) * (M + 1) = (m - 1) * M + (m - 1) := by ring
      have : (m - 1) * M + M = m * M := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have hMm : M ≤ 2 * (m * M) := by
        have := Nat.le_mul_of_pos_left M (by omega : 0 < m); omega
      have h2mM : 2 * (m * M) = m * M + m * M := by ring
      omega
  have hgap : m + M - 2 ≤ (K * L + ε * m) / 2 - ε := by
    rw [← hKL_eq]
    have hmM : m ≤ M := min_le_max
    have hpar : (ε = 0 ∧ (Even m ∨ Even M)) ∨ (ε = 1 ∧ Odd m ∧ Odd M) := by
      have ho : (Odd K ∧ Odd L) ↔ (Odd m ∧ Odd M) := by
        rcases le_total K L with h | h <;>
          [rw [show m = K from min_eq_left h, show M = L from max_eq_right h];
           rw [show m = L from min_eq_right h, show M = K from max_eq_left h, and_comm]]
      dsimp only [ε]
      by_cases hodd : Odd m ∧ Odd M
      · rw [ite_eq_left (ho.mpr hodd)]; exact Or.inr ⟨rfl, hodd⟩
      · rw [ite_eq_right (mt ho.mp hodd)]; refine Or.inl ⟨rfl, ?_⟩
        rcases Nat.even_or_odd m with h | h <;> rcases Nat.even_or_odd M with h' | h' <;>
          first | exact Or.inl h | exact Or.inr h' | exact absurd ⟨h, h'⟩ hodd
    rcases hpar with ⟨hε, hmM_ev⟩ | ⟨hε, hm_odd, hM_odd⟩
    · rw [hε, zero_mul, add_zero, Nat.sub_zero]
      have hev : Even (m * M) := by
        rcases hmM_ev with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
          [exact ⟨j * M, by rw [hj]; ring⟩; exact ⟨m * j, by rw [hj]; ring⟩]
      have := mul_nonneg (by omega : (0 : ℤ) ≤ m - 2) (by omega : (0 : ℤ) ≤ M - 2)
      have : 2 * (m + M - 2) ≤ m * M := by
        zify [show 2 ≤ m + M by omega]
        linarith [show ((m : ℤ) - 2) * (M - 2) = m * M - 2 * (m + M - 2) by ring]
      rcases hev with ⟨q, hq⟩; omega
    · rw [hε, one_mul]
      have hm3 : 3 ≤ m := by by_contra hlt; obtain ⟨j, hj⟩ := hm_odd; omega
      have hev : Even (m * M + m) := by
        rcases hm_odd with ⟨j, hj⟩
        rcases hM_odd with ⟨k, hk⟩
        exact ⟨(2 * j + 1) * (k + 1), by rw [hj, hk]; ring⟩
      have := mul_nonneg (by omega : (0 : ℤ) ≤ m - 2) (by omega : (0 : ℤ) ≤ M - 1)
      have : 2 * (m + M - 2 + 1) ≤ m * M + m := by
        zify [show 2 ≤ m + M by omega]
        linarith [show ((m : ℤ) - 2) * (M - 1) = m * M + m - 2 * (m + M - 1) by ring]
      rcases hev with ⟨q, hq⟩; omega
  have hB2 : gaspBenchmark K L T ≤ K * L + ((K * L + ε * m) / 2 + 2 * T - 1 - ε) := by
    by_cases hT1 : T = 1
    · subst hT1; rw [gaspBenchmark_of_T_eq_one hK1 hL1]; omega
    · have : gaspBenchmark K L T ≤ symmGaspSmallPrecompServers K L T := by
        rw [gaspBenchmark_def]; exact min_le_left _ _
      have hsmall := symmGaspSmallPrecompServers_eq hK1 hL1 hT
      rw [← Nat.cast_mul] at hsmall
      have hdiv_nn : 0 ≤ ((T : ℤ) - 2) / min (K : ℤ) L := Int.ediv_nonneg (by omega) (by omega)
      have hε_le1 : ε ≤ 1 := by dsimp [ε]; split_ifs <;> omega
      have hKL4 : 4 ≤ K * L := Nat.mul_le_mul hK hL
      have hε_div : ε ≤ (K * L + ε * m) / 2 := by omega
      omega
  omega

/-- Counterexample showing that the literal Table 2 (`\PG`) formula in `main.tex:981` drops below
`B` when `min K L = 1`: at `(K, L, T) = (1, 5, 2)` (`T ≥ 2`), the Table 2 `\PG` expression equals
`10 < 11 = gaspBenchmark 1 5 2`. -/
theorem pg_ge_benchmark_counterexample_152 :
    let ε := if Odd (1 : ℕ) ∧ Odd (5 : ℕ) then 1 else 0
    1 * 5 + min (max 1 5 + min 1 5 * 2 - 1) ((1 * 5 + ε * min 1 5) / 2 + 2 * 2 - 1 - ε) <
      gaspBenchmark 1 5 2 := by
  rw [gaspBenchmark_of_min_eq_one (by omega) (by omega) (by omega) rfl]
  dsimp only
  decide

/-- Table 2 (Cartesian): `gaspBenchmark K L T < K * L + T * (K + L)` for `1 ≤ K, L, T`. -/
theorem cartesian_gt_benchmark {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    gaspBenchmark K L T < K * L + T * (K + L) := by
  have hB_le : gaspBenchmark K L T ≤ symmGaspBigPrecompServers K L T := by
    rw [gaspBenchmark_def]; exact min_le_right _ _
  set m := min K L
  set M := max K L
  have hKL_eq : m * M = K * L := min_mul_max K L
  have hKpL : m + M = K + L := min_add_max K L
  have hMT : M ≤ T * M := Nat.le_mul_of_pos_left M hT
  have hmT : T ≤ T * m := Nat.le_mul_of_pos_right T (by omega : 1 ≤ m)
  by_cases hm : m = 1
  · rw [gaspBenchmark_of_min_eq_one hK hL hT hm, show max K L = M from rfl,
      ← hKL_eq, ← hKpL, hm, one_mul]
    have : T * (1 + M) = T + T * M := by ring
    omega
  · have hm2 : 2 ≤ m := by omega
    by_cases hTM : T ≤ M
    · rw [symmGaspBigPrecompServers_of_le_max hK hL hT hm2 hTM] at hB_le
      change gaspBenchmark K L T ≤ K * L + M + (m - 1) * T at hB_le
      have h1 : (m - 1) * T + T = m * T := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
      have h2 : T * (K + L) = T * m + T * M := by rw [← hKpL]; ring
      have h3 : m * T = T * m := Nat.mul_comm m T
      omega
    · rw [symmGaspBigPrecompServers_of_max_le hK hL hT hm2 (by omega)] at hB_le
      change gaspBenchmark K L T ≤ 2 * K * L - M + T at hB_le
      have h1 := Nat.mul_le_mul_right (m + M - 1) (by omega : M ≤ T)
      have h2 : M * (m + M - 1) + M = m * M + M * M := by
        zify [show 1 ≤ m + M by omega]; ring
      have h3 : 1 ≤ M * M := Nat.mul_pos (by omega) (by omega)
      have hM_le : M ≤ 2 * K * L := by
        have : M ≤ m * M := Nat.le_mul_of_pos_left _ (by omega)
        rw [hKL_eq] at this
        have : 2 * K * L = 2 * (K * L) := by ring
        omega
      zify [hM_le, show 1 ≤ m + M by omega] at hB_le h1 h2 h3 ⊢
      have hKpLZ : (m : ℤ) + M = (K : ℤ) + L := by exact_mod_cast hKpL
      have hKLZ : (m : ℤ) * M = (K : ℤ) * L := by exact_mod_cast hKL_eq
      have hTexp : (T : ℤ) * ((m : ℤ) + M - 1) = (T : ℤ) * ((K : ℤ) + L) - T := by
        rw [← hKpLZ]; ring
      linarith

/-- Table 2 (Projective line): `K * L + K + L = gaspBenchmark K L 2` for `1 ≤ K, L`. -/
theorem projectiveLine_eq_benchmark {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) :
    K * L + K + L = gaspBenchmark K L 2 := by
  zify
  rw [gaspBenchmark_eq hK hL le_rfl]
  split_ifs with hm
  · have hmZ : min (K : ℤ) L = 1 := by rw [← Nat.cast_min, hm]; rfl
    have hKL : (K : ℤ) * L = max (K : ℤ) L := by
      rw [← min_mul_max (K : ℤ) L, hmZ, one_mul]
    have hKpL : 1 + max (K : ℤ) L = K + L := by
      rw [← min_add_max (K : ℤ) L, hmZ]
    omega
  · have hM2 : max K L ≤ K * L := by
      have : max K L ≤ min K L * max K L := Nat.le_mul_of_pos_left _ (by omega)
      rwa [min_mul_max] at this
    have hprod := mul_nonneg (by rw [← Nat.cast_min]; omega : (0 : ℤ) ≤ min (K : ℤ) L - 2)
      (by rw [← Nat.cast_max]; omega : (0 : ℤ) ≤ max (K : ℤ) L - 1)
    have hKpL : (K : ℤ) + L = min (K : ℤ) L + max (K : ℤ) L := (min_add_max (K : ℤ) (L : ℤ)).symm
    have hKL_eq : (K : ℤ) * L = min (K : ℤ) L * max (K : ℤ) L :=
      (min_mul_max (K : ℤ) (L : ℤ)).symm
    have h2sub2 : ((2 : ℕ) : ℤ) - 2 = 0 := rfl
    rw [h2sub2, Int.zero_ediv]
    have : (K : ℤ) + L ≤ (K : ℤ) * L - max (K : ℤ) L + 2 := by
      linarith [hprod, show (min (K : ℤ) L - 2) * (max (K : ℤ) L - 1) =
        min (K : ℤ) L * max (K : ℤ) L - 2 * max (K : ℤ) L - min (K : ℤ) L + 2 by ring]
    omega

/-- Table 2 (Unified $\mathsf{GRASP}$ endpoint identity): minimum of `graspUnifiedPrecompServers`
over `a ∈ {K, L}` and `r ∈ {1, min a T}` equals `gaspBenchmark K L T` (Section 6). -/
theorem graspUnified_endpoints_eq_benchmark {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    min (min (graspUnifiedPrecompServers K L T K 1) (graspUnifiedPrecompServers L K T L 1))
        (min (graspUnifiedPrecompServers K L T K (min K T))
          (graspUnifiedPrecompServers L K T L (min L T))) =
      gaspBenchmark K L T := by
  rw [graspUnified_eq_gasp_at_K hK hL le_rfl hK, graspUnified_eq_gasp_at_K hL hK le_rfl hL,
    graspUnified_eq_gasp_at_K hK hL (by omega : 1 ≤ min K T) (Nat.min_le_left K T),
    graspUnified_eq_gasp_at_K hL hK (by omega : 1 ≤ min L T) (Nat.min_le_left L T),
    ← gaspBigPrecompServers_def, ← gaspBigPrecompServers_def,
    ← symmGaspBigPrecompServers_def, gaspBenchmark_def,
    symmGaspSmallPrecompServers_def, symmGaspPrecompServers_def]

/-- Table 2 (Unified $\mathsf{GRASP}$ comparison): for all `1 ≤ K, L, T`, unified $\mathsf{GRASP}$
never uses more servers than `B` (Section 6). -/
theorem graspUnified_le_benchmark {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    ∃ (a₁ r₁ a₂ r₂ : ℕ), (K + 1) / 2 ≤ a₁ ∧ a₁ ≤ K ∧ 1 ≤ r₁ ∧ r₁ ≤ min a₁ T ∧
      (L + 1) / 2 ≤ a₂ ∧ a₂ ≤ L ∧ 1 ≤ r₂ ∧ r₂ ≤ min a₂ T ∧
      min (graspUnifiedPrecompServers K L T a₁ r₁) (graspUnifiedPrecompServers L K T a₂ r₂) ≤
        gaspBenchmark K L T := by
  have h := graspUnified_endpoints_eq_benchmark hK hL hT
  by_cases hle : min (graspUnifiedPrecompServers K L T K 1) (graspUnifiedPrecompServers L K T L 1) ≤
      min (graspUnifiedPrecompServers K L T K (min K T))
        (graspUnifiedPrecompServers L K T L (min L T))
  · exact ⟨K, 1, L, 1, by omega, le_rfl, le_rfl, by omega, by omega, le_rfl, le_rfl, by omega,
    by omega⟩
  · exact ⟨K, min K T, L, min L T, by omega, le_rfl, by omega, le_rfl, by omega, le_rfl, by omega,
      le_rfl, by omega⟩

end Papers.arxiv_2405_06121
