module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.Basic
public import Papers.arxiv_2405_09775.LebesgueLorentz
public import PaperLib.Analysis.Interpolation.ApproxOperator
public import PaperLib.Analysis.Interpolation.ApproxReiteration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Bilateral Bernstein–Jackson Inequalities, Corollaries, and Layer-Cake Equimeasurability

Formalization of Section 2 (`oll2024.tex:129–457`) and the equimeasurability and layer-cake
identities of Section 3 (`oll2024.tex:486, 504`) of Oleh Lopushansky's paper on bilateral
approximations in quasi-normed Abelian groups under standard Lean axioms.
-/

public noncomputable section

open Filter Function Interpolation MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2405_09775

/-! ### 1. Aoki–Rolewicz renorming -/

private lemma list_foldr_max_props (l : List ℕ) (hl : l ≠ []) :
    l.foldr max 0 ∈ l ∧ ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      obtain ⟨hmem, hle⟩ := ih (List.cons_ne_nil b t')
      rw [List.foldr_cons]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rcases le_total a ((b :: t').foldr max 0) with h | h
        · rw [max_eq_right h]; exact List.mem_cons_of_mem a hmem
        · rw [max_eq_left h]; exact List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact le_max_left _ _
        · exact (hle x hx).trans (le_max_right _ _)

private lemma kraft_tree_le {A : Type*} [AddCommGroup A] {g : A → ℝ}
    (hg0 : g 0 = 0) (hg_max : ∀ u v : A, g (u + v) ≤ 2 * max (g u) (g v)) :
    ∀ (n : ℕ) (L : List (A × ℕ)),
      (L.map Prod.snd).sum + L.length ≤ n →
      ∀ {C : ℝ}, 0 ≤ C →
      (∀ p ∈ L, g p.1 ≤ C * (1 / 2 : ℝ) ^ p.2) →
      (L.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum ≤ 1 →
      g (L.map Prod.fst).sum ≤ C := by
  intro n
  induction n with
  | zero =>
    intro L hn C hC _ _
    have hlen : L.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hlen]
    simpa [hg0] using hC
  | succ n ih =>
    intro L hn C hC hbd hsum
    rcases L with _ | ⟨p₀, _ | ⟨p₁, t⟩⟩
    · simpa [hg0] using hC
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (hbd p₀ (by simp)).trans
        (mul_le_of_le_one_right hC (pow_le_one₀ (by norm_num) (by norm_num)))
    · set L : List (A × ℕ) := p₀ :: p₁ :: t
      have hne : L.map Prod.snd ≠ [] := by simp [L]
      set dmax := (L.map Prod.snd).foldr max 0
      obtain ⟨hdmax_mem, hdmax_le⟩ := list_foldr_max_props (L.map Prod.snd) hne
      have hdmax_pos : 1 ≤ dmax := by
        by_contra h0
        have hd0 : dmax = 0 := by omega
        have hall0 : ∀ p ∈ L, (1 / 2 : ℝ) ^ p.2 = 1 := fun p hp ↦ by
          have hp0 : p.2 = 0 :=
            Nat.eq_zero_of_le_zero ((hdmax_le p.2 (List.mem_map_of_mem hp)).trans_eq hd0)
          simp [hp0]
        have hsum_len : (L.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum = (L.length : ℝ) := by
          trans (L.map (fun _ ↦ (1 : ℝ))).sum
          · congr 1; exact List.map_congr_left fun p hp ↦ hall0 p hp
          · simp
        have hlen2 : (2 : ℝ) ≤ (L.length : ℝ) := by exact_mod_cast (by simp [L] : 2 ≤ L.length)
        linarith
      obtain ⟨⟨x₁, d₁⟩, hx₁_mem, hd₁⟩ := List.mem_map.mp hdmax_mem
      dsimp only at hd₁; subst hd₁
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hx₁_mem
      set rest := l₁ ++ l₂
      have hperm₁ : L.Perm ((x₁, dmax) :: rest) := by rw [hl]; exact List.perm_middle
      have hfst₁ : (L.map Prod.fst).sum = x₁ + (rest.map Prod.fst).sum := by
        simpa using (hperm₁.map Prod.fst).sum_eq
      have hsnd₁ : (L.map Prod.snd).sum = dmax + (rest.map Prod.snd).sum := by
        simpa using (hperm₁.map Prod.snd).sum_eq
      have hlen₁ : L.length = rest.length + 1 := by simpa using hperm₁.length_eq
      have hwt₁ : (L.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum =
          (1 / 2 : ℝ) ^ dmax + (rest.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum := by
        simpa using (hperm₁.map (fun p : A × ℕ ↦ (1 / 2 : ℝ) ^ p.2)).sum_eq
      have hbd_rest : ∀ p ∈ rest, g p.1 ≤ C * (1 / 2 : ℝ) ^ p.2 :=
        fun p hp ↦ hbd p (hperm₁.symm.subset (List.mem_cons_of_mem _ hp))
      have hd_rest : ∀ p ∈ rest, p.2 ≤ dmax := fun p hp ↦
        hdmax_le p.2 (List.mem_map_of_mem (hperm₁.symm.subset (List.mem_cons_of_mem _ hp)))
      have hpow_step : (1 / 2 : ℝ) ^ (dmax - 1) = 2 * (1 / 2 : ℝ) ^ dmax := by
        conv_rhs => rw [show dmax = (dmax - 1) + 1 by omega, pow_succ]
        ring
      classical
      by_cases h2 : ∃ p ∈ rest, p.2 = dmax
      · obtain ⟨⟨x₂, d₂⟩, hx₂_mem, hd₂⟩ := h2
        dsimp only at hd₂; subst hd₂
        obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hx₂_mem
        set rest' := r₁ ++ r₂
        have hperm₂ : rest.Perm ((x₂, dmax) :: rest') := by rw [hr]; exact List.perm_middle
        have hfst₂ : (rest.map Prod.fst).sum = x₂ + (rest'.map Prod.fst).sum := by
          simpa using (hperm₂.map Prod.fst).sum_eq
        have hsnd₂ : (rest.map Prod.snd).sum = dmax + (rest'.map Prod.snd).sum := by
          simpa using (hperm₂.map Prod.snd).sum_eq
        have hlen₂ : rest.length = rest'.length + 1 := by simpa using hperm₂.length_eq
        have hwt₂ : (rest.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum =
            (1 / 2 : ℝ) ^ dmax + (rest'.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum := by
          simpa using (hperm₂.map (fun p : A × ℕ ↦ (1 / 2 : ℝ) ^ p.2)).sum_eq
        let L' : List (A × ℕ) := (x₁ + x₂, dmax - 1) :: rest'
        have hmeas' : (L'.map Prod.snd).sum + L'.length ≤ n := by
          simp only [L', List.map_cons, List.sum_cons, List.length_cons]
          omega
        have hbd' : ∀ p ∈ L', g p.1 ≤ C * (1 / 2 : ℝ) ^ p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hx₁_bd := hbd (x₁, dmax) hx₁_mem
            have hx₂_bd := hbd_rest (x₂, dmax) hx₂_mem
            dsimp only at hx₁_bd hx₂_bd ⊢
            calc g (x₁ + x₂) ≤ 2 * max (g x₁) (g x₂) := hg_max x₁ x₂
              _ ≤ 2 * (C * (1 / 2 : ℝ) ^ dmax) :=
                  mul_le_mul_of_nonneg_left (max_le hx₁_bd hx₂_bd) zero_le_two
              _ = C * (1 / 2 : ℝ) ^ (dmax - 1) := by rw [hpow_step]; ring
          · exact hbd_rest p (hperm₂.symm.subset (List.mem_cons_of_mem _ hp'))
        have hsum' : (L'.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum ≤ 1 := by
          simp only [L', List.map_cons, List.sum_cons, hpow_step]
          linarith [hsum, hwt₁, hwt₂]
        have hres := ih L' hmeas' hC hbd' hsum'
        simpa [L', hfst₁, hfst₂, add_assoc] using hres
      · push Not at h2
        have hlt_rest : ∀ p ∈ rest, p.2 ≤ dmax - 1 := fun p hp ↦ by
          have := hd_rest p hp; have := h2 p hp; omega
        let L' : List (A × ℕ) := (x₁, dmax - 1) :: rest
        have hmeas' : (L'.map Prod.snd).sum + L'.length ≤ n := by
          simp only [L', List.map_cons, List.sum_cons, List.length_cons]
          omega
        have hbd' : ∀ p ∈ L', g p.1 ≤ C * (1 / 2 : ℝ) ^ p.2 := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine (hbd (x₁, dmax) hx₁_mem).trans ?_
            have hle_pow : (1 / 2 : ℝ) ^ dmax ≤ (1 / 2 : ℝ) ^ (dmax - 1) := by
              rw [hpow_step]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) dmax]
            exact mul_le_mul_of_nonneg_left hle_pow hC
          · exact hbd_rest p hp'
        have hsum' : (L'.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum ≤ 1 := by
          have hS_real : ∀ rp : List (A × ℕ), (∀ q ∈ rp, q.2 ≤ dmax) →
              ((rp.map (fun p ↦ (2 : ℕ) ^ (dmax - p.2))).sum : ℝ) =
                (2 : ℝ) ^ dmax * (rp.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum := by
            intro rp hrp; induction rp with
            | nil => simp
            | cons p rp ih_rp =>
              have hp_le := hrp p (by simp)
              have ih' := ih_rp fun q hq ↦ hrp q (by simp [hq])
              simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
                mul_add, ih']
              congr 1
              rw [show (2 : ℝ) ^ dmax = (2 : ℝ) ^ (dmax - p.2) * (2 : ℝ) ^ p.2 by
                rw [← pow_add, Nat.sub_add_cancel hp_le], mul_assoc, ← mul_pow,
                show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow, mul_one]
          have hS_even : ∀ rp : List (A × ℕ), (∀ q ∈ rp, q.2 ≤ dmax - 1) →
              2 ∣ (rp.map (fun p ↦ 2 ^ (dmax - p.2))).sum := by
            intro rp hrp; induction rp with
            | nil => simp
            | cons p rp ih_rp =>
              have hp_le := hrp p (by simp)
              have hdvd1 : 2 ∣ 2 ^ (dmax - p.2) :=
                dvd_pow_self 2 (by omega : dmax - p.2 ≠ 0)
              exact dvd_add hdvd1 (ih_rp fun q hq ↦ hrp q (by simp [hq]))
          set S_nat : ℕ := (rest.map (fun p ↦ 2 ^ (dmax - p.2))).sum
          have hS_eq : (S_nat : ℝ) =
              (2 : ℝ) ^ dmax * (rest.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum :=
            hS_real rest hd_rest
          have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ dmax := by positivity
          have h1_real : 1 + (S_nat : ℝ) ≤ (2 : ℝ) ^ dmax := by
            have hmul := mul_le_mul_of_nonneg_left (hwt₁ ▸ hsum) h2d_pos.le
            rw [mul_add, mul_one, ← hS_eq, ← mul_pow,
              show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow] at hmul
            exact hmul
          have h1_nat : 1 + S_nat ≤ 2 ^ dmax := by exact_mod_cast h1_real
          obtain ⟨k, hk⟩ := hS_even rest hlt_rest
          have h2_nat : 2 + S_nat ≤ 2 ^ dmax := by
            have hdvd_dmax : 2 ∣ 2 ^ dmax := dvd_pow_self 2 (by omega : dmax ≠ 0)
            obtain ⟨m, hm⟩ := hdvd_dmax
            omega
          have h2_real : 2 + (S_nat : ℝ) ≤ (2 : ℝ) ^ dmax := by exact_mod_cast h2_nat
          have hinv_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ dmax := by positivity
          have hdiv := mul_le_mul_of_nonneg_left h2_real hinv_pos.le
          rw [mul_add, hS_eq, ← mul_assoc, ← mul_pow,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul] at hdiv
          simp only [L', List.map_cons, List.sum_cons, hpow_step]
          linarith
        have hres := ih L' hmeas' hC hbd' hsum'
        simpa [L', hfst₁] using hres

section AokiRolewicz
variable {A : Type*} [AddCommGroup A] [Norm A] {K : ℝ}

/-- Aoki–Rolewicz exponent `ρ` satisfies `0 < ρ ≤ 1` and `(2 * K) ^ ρ = 2`. -/
theorem aokiRolewicz_exponent_props (hA : NormedSpace.IsQuasiNormedGroup A K) :
    0 < NormedSpace.aokiRolewiczExponent K ∧ NormedSpace.aokiRolewiczExponent K ≤ 1 ∧
      (2 * K) ^ NormedSpace.aokiRolewiczExponent K = 2 :=
  ⟨NormedSpace.aokiRolewiczExponent_pos hA.one_le,
    NormedSpace.aokiRolewiczExponent_le_one hA.one_le,
    NormedSpace.two_mul_rpow_aokiRolewiczExponent hA.one_le⟩

/-- Summary of `pNormRenorm` properties for `NormedSpace.IsQuasiNormedGroup A K`. -/
theorem aokiRolewicz_pNormRenorm (hA : NormedSpace.IsQuasiNormedGroup A K) :
    let ρ := NormedSpace.aokiRolewiczExponent K
    (2 * K) ^ ρ = 2 ∧
    (∀ x : A, NormedSpace.pNormRenorm (norm : A → ℝ) ρ x ≤ ‖x‖) ∧
    (∀ x : A, (4 : ℝ) ^ (-(1 / ρ)) * ‖x‖ ≤ NormedSpace.pNormRenorm (norm : A → ℝ) ρ x) ∧
    (∀ x y : A, NormedSpace.pNormRenorm (norm : A → ℝ) ρ (x + y) ^ ρ ≤
      NormedSpace.pNormRenorm (norm : A → ℝ) ρ x ^ ρ +
        NormedSpace.pNormRenorm (norm : A → ℝ) ρ y ^ ρ) ∧
    NormedSpace.IsQuasiNormedGroupFun ((2 : ℝ) ^ (1 / ρ - 1))
      (NormedSpace.pNormRenorm (norm : A → ℝ) ρ) :=
  ⟨NormedSpace.two_mul_rpow_aokiRolewiczExponent hA.one_le, hA.pNormRenorm_le, hA.le_pNormRenorm,
    hA.pNormRenorm_add_rpow_le, hA.isQuasiNormedGroupFun_pNormRenorm⟩

private lemma list_sum_rpow_le_two_mul (hA : NormedSpace.IsQuasiNormedGroup A K) (l : List A) :
    ‖l.sum‖ ^ NormedSpace.aokiRolewiczExponent K ≤
      2 * (l.map (fun u ↦ ‖u‖ ^ NormedSpace.aokiRolewiczExponent K)).sum := by
  set ρ := NormedSpace.aokiRolewiczExponent K
  have hρ0 := NormedSpace.aokiRolewiczExponent_pos hA.one_le
  have h2K : (2 * K) ^ ρ = 2 := NormedSpace.two_mul_rpow_aokiRolewiczExponent hA.one_le
  let g : A → ℝ := fun u ↦ ‖u‖ ^ ρ
  have hg0 : g 0 = 0 := by
    dsimp only [g]; rw [hA.norm_zero, Real.zero_rpow hρ0.ne']
  have hg_nn : ∀ u : A, 0 ≤ g u := fun u ↦ Real.rpow_nonneg (hA.norm_nonneg u) ρ
  have hg_zero : ∀ {u : A}, g u = 0 ↔ u = 0 := fun {u} ↦ by
    dsimp only [g]; rw [Real.rpow_eq_zero (hA.norm_nonneg u) hρ0.ne', hA.norm_eq_zero u]
  have hg_max : ∀ u v : A, g (u + v) ≤ 2 * max (g u) (g v) := fun u v ↦ by
    have htri : ‖u + v‖ ≤ (2 * K) * max ‖u‖ ‖v‖ := by
      have hsum : ‖u‖ + ‖v‖ ≤ 2 * max ‖u‖ ‖v‖ := by
        linarith [le_max_left ‖u‖ ‖v‖, le_max_right ‖u‖ ‖v‖]
      calc ‖u + v‖ ≤ K * (‖u‖ + ‖v‖) := hA.add_le u v
        _ ≤ K * (2 * max ‖u‖ ‖v‖) := mul_le_mul_of_nonneg_left hsum hA.pos.le
        _ = (2 * K) * max ‖u‖ ‖v‖ := by ring
    have hmx_nn : 0 ≤ max ‖u‖ ‖v‖ := (hA.norm_nonneg u).trans (le_max_left _ _)
    calc g (u + v) ≤ ((2 * K) * max ‖u‖ ‖v‖) ^ ρ :=
          Real.rpow_le_rpow (hA.norm_nonneg _) htri hρ0.le
      _ = (2 * K) ^ ρ * max ‖u‖ ‖v‖ ^ ρ :=
          Real.mul_rpow (by linarith [hA.one_le]) hmx_nn
      _ = 2 * max (g u) (g v) := by
          rw [h2K]; congr 1
          rcases le_total ‖u‖ ‖v‖ with hle | hle
          · rw [max_eq_right hle, max_eq_right (Real.rpow_le_rpow (hA.norm_nonneg u) hle hρ0.le)]
          · rw [max_eq_left hle, max_eq_left (Real.rpow_le_rpow (hA.norm_nonneg v) hle hρ0.le)]
  set S : ℝ := (l.map g).sum
  have hS_nn : 0 ≤ S := List.sum_nonneg fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨u, _, rfl⟩; exact hg_nn u
  rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
  · have hmem0 : ∀ u ∈ l, u = 0 := by
      have hmap0 : ∀ y ∈ l.map g, y = 0 := fun y hy ↦ le_antisymm
        ((List.single_le_sum (fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; exact hg_nn v) y hy).trans hS0.symm.le)
        (by rcases List.mem_map.mp hy with ⟨v, _, rfl⟩; exact hg_nn v)
      exact fun u hu ↦ hg_zero.mp (hmap0 (g u) (List.mem_map_of_mem hu))
    have hl0 : l.sum = 0 := by
      clear hS0 hS_nn S
      induction l with
      | nil => simp
      | cons a t ih =>
        have ha : a = 0 := hmem0 a (by simp)
        have ht : t.sum = 0 := ih fun u hu ↦ hmem0 u (by simp [hu])
        simp [ha, ht]
    change g l.sum ≤ 2 * S
    rw [hl0, hg0, ← hS0, mul_zero]
  · have hstrip : ∀ m : List A, ∃ m₀ : List A,
        m₀.sum = m.sum ∧ (m₀.map g).sum = (m.map g).sum ∧ ∀ u ∈ m₀, 0 < g u := by
      intro m; induction m with
      | nil => exact ⟨[], rfl, rfl, fun _ h ↦ by simp at h⟩
      | cons a t ih =>
        rcases ih with ⟨t₀, hts, htg, htpos⟩
        by_cases ha : g a = 0
        · have ha0 : a = 0 := hg_zero.mp ha
          exact ⟨t₀, by simp [hts, ha0], by simp [htg, ha], htpos⟩
        · exact ⟨a :: t₀, by simp [hts], by simp [htg], fun u hu ↦ by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact lt_of_le_of_ne (hg_nn _) (Ne.symm ha)
            · exact htpos u hu⟩
    obtain ⟨l₀, hl₀_sum, hl₀_g, hl₀_pos⟩ := hstrip l
    have htend : ∀ u : A, 0 < g u → ∃ m : ℕ, (1 / 2 : ℝ) ^ m < g u / S := fun u hu ↦
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds (div_pos hu hSpos))).exists
    classical
    let d : A → ℕ := fun u ↦ if h : 0 < g u then Nat.find (htend u h) else 0
    have hd_spec : ∀ u ∈ l₀, (1 / 2 : ℝ) ^ d u < g u / S ∧ g u / S ≤ 2 * (1 / 2 : ℝ) ^ d u := by
      intro u hu
      have hu_pos := hl₀_pos u hu
      have hd_eq : d u = Nat.find (htend u hu_pos) := by
        dsimp only [d]; split_ifs; rfl
      have hlt : (1 / 2 : ℝ) ^ d u < g u / S := hd_eq ▸ Nat.find_spec (htend u hu_pos)
      have hle_one : g u / S ≤ 1 := (div_le_one hSpos).mpr <| by
        rw [show S = (l₀.map g).sum from hl₀_g.symm]
        exact List.single_le_sum (fun z hz ↦ by
          rcases List.mem_map.mp hz with ⟨v, _, rfl⟩; exact hg_nn v) (g u) (List.mem_map_of_mem hu)
      have hd_ne0 : d u ≠ 0 := fun hd0 ↦ by
        rw [hd0, pow_zero] at hlt; linarith
      have hfind_ne0 : Nat.find (htend u hu_pos) ≠ 0 := hd_eq ▸ hd_ne0
      have hmin := hd_eq ▸ Nat.find_min (htend u hu_pos)
        (Nat.sub_lt (Nat.pos_of_ne_zero hfind_ne0) one_pos)
      push Not at hmin
      have hpow : (1 / 2 : ℝ) ^ (d u - 1) = 2 * (1 / 2 : ℝ) ^ d u := by
        conv_rhs => rw [show d u = (d u - 1) + 1 by omega, pow_succ]
        ring
      exact ⟨hlt, hpow ▸ hmin⟩
    let L : List (A × ℕ) := l₀.map fun u ↦ (u, d u)
    have hL_fst : (L.map Prod.fst).sum = l.sum := by
      rw [← hl₀_sum]; simp [L, List.map_map, Function.comp_def]
    have hL_bd : ∀ p ∈ L, g p.1 ≤ (2 * S) * (1 / 2 : ℝ) ^ p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
      have hle := (hd_spec u hu).2
      have hmul := mul_le_mul_of_nonneg_right hle hSpos.le
      rw [div_mul_cancel₀ _ hSpos.ne'] at hmul
      linarith
    have hL_sum : (L.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum ≤ 1 := by
      have hle_map : (L.map (fun p ↦ (1 / 2 : ℝ) ^ p.2)).sum ≤
          (l₀.map (fun u ↦ g u / S)).sum := by
        simp only [L, List.map_map, Function.comp_def]
        exact List.sum_le_sum fun u hu ↦ (hd_spec u hu).1.le
      have hdiv_sum : ∀ m : List A, (m.map (fun u ↦ g u / S)).sum = (m.map g).sum / S := by
        intro m; induction m with
        | nil => simp
        | cons a t ih => simp [add_div, ih]
      rw [hdiv_sum l₀, hl₀_g, div_self hSpos.ne'] at hle_map
      exact hle_map
    have hres := kraft_tree_le hg0 hg_max ((L.map Prod.snd).sum + L.length) L le_rfl
      (by linarith) hL_bd hL_sum
    rwa [hL_fst] at hres

/-- `N' x := pNormRenorm norm ρ x ^ ρ` is an equivalent `1`-quasi-norm (`N' ≤ ‖·‖^ρ ≤ 2 N'`). -/
theorem aokiRolewicz_oneQuasiNorm (hA : NormedSpace.IsQuasiNormedGroup A K) :
    let ρ := NormedSpace.aokiRolewiczExponent K
    let N' : A → ℝ := fun x ↦ NormedSpace.pNormRenorm (norm : A → ℝ) ρ x ^ ρ
    NormedSpace.IsQuasiNormedGroupFun 1 N' ∧ ∀ x : A, N' x ≤ ‖x‖ ^ ρ ∧ ‖x‖ ^ ρ ≤ 2 * N' x := by
  intro ρ N'; have hρ0 := NormedSpace.aokiRolewiczExponent_pos hA.one_le
  have hfun := hA.isQuasiNormedGroupFun_pNormRenorm
  refine ⟨⟨le_rfl, fun x ↦ Real.rpow_nonneg (hfun.nonneg x) ρ, fun x ↦ by
      dsimp only [N']; rw [Real.rpow_eq_zero (hfun.nonneg x) hρ0.ne', hfun.eq_zero_iff x],
    fun x ↦ by dsimp only [N']; rw [hfun.neg x],
    fun x y ↦ (one_mul (N' x + N' y)).symm ▸ hA.pNormRenorm_add_rpow_le x y⟩,
    fun x ↦ ⟨Real.rpow_le_rpow (hfun.nonneg x) (hA.pNormRenorm_le x) hρ0.le, ?_⟩⟩
  let S : Set ℝ := {r : ℝ | ∃ l : List A, l.sum = x ∧ r = (l.map (fun u ↦ ‖u‖ ^ ρ)).sum}
  have hS_ne : S.Nonempty := ⟨‖x‖ ^ ρ, [x], by simp, by simp⟩
  have hS_nn : 0 ≤ sInf S := Real.sInf_nonneg fun r ⟨l, _, hr⟩ ↦ hr ▸ List.sum_nonneg fun y hy ↦ by
    rcases List.mem_map.mp hy with ⟨u, _, rfl⟩
    exact Real.rpow_nonneg (hA.norm_nonneg u) ρ
  have hN'_eq : N' x = sInf S := by
    dsimp only [N']
    rw [NormedSpace.pNormRenorm_apply]
    change (sInf S ^ (1 / ρ)) ^ ρ = sInf S
    rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hρ0.ne', Real.rpow_one]
  have hlow : (1 / 2 : ℝ) * ‖x‖ ^ ρ ≤ sInf S := le_csInf hS_ne fun r ⟨l, hl, hr⟩ ↦ by
    rw [hr, ← hl]
    linarith [list_sum_rpow_le_two_mul hA l]
  linarith

end AokiRolewicz

/-! ### 2. Approximation scale `ℬ_τ^s` in `(θ, q)` parameters -/

section ApproxScaleThetaQ
variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-- Approximation space `ℬ_τ^s(A₀, A₁)` in `(θ, q)` parameters (`s = (1 - θ) / θ`, `τ = θ q`). -/
abbrev ApproxScaleSpaceThetaQ (θ : ℝ) (q : ℝ≥0∞) : Type _ :=
  C.ApproxScaleSpace (sOfTheta θ) (tauOfThetaQ θ q)

/-- `ApproxScaleSpaceThetaQ C θ q` is a quasi-normed Abelian group for `0 < θ`, `q ≠ 0`. -/
theorem approxScaleSpaceThetaQ_isQuasiNormedGroup (hsep : C.IsSeparated) {θ : ℝ} (hθ0 : 0 < θ)
    {q : ℝ≥0∞} (hq : q ≠ 0) :
    NormedSpace.IsQuasiNormedGroup (ApproxScaleSpaceThetaQ C θ q)
      (C.approxScaleQuasiModulus (sOfTheta θ) (tauOfThetaQ θ q)) :=
  GroupCouple.ApproxScaleSpace.isQuasiNormedGroup hsep (tauOfThetaQ_ne_zero hθ0 hq)

private lemma mul_two_rpow_s_le_printedBerghLofstromKappa (s : ℝ) (q : ℝ≥0∞) :
    C.K₁ * (2 * C.K₀) ^ s ≤ printedBerghLofstromKappa C.K₀ C.K₁ s q := by
  rw [printedBerghLofstromKappa_apply, Real.mul_rpow zero_le_two C.K₀_pos.le]
  have h2s : (2 : ℝ) ^ s ≤ 2 * max 1 ((2 : ℝ) ^ (s - 1)) := by
    conv_lhs => rw [show s = 1 + (s - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
  have hmax2 : (0 : ℝ) ≤ max 1 ((2 : ℝ) ^ (s - 1)) := le_trans zero_le_one (le_max_left _ _)
  have hmaxK := (Real.rpow_nonneg C.K₀_pos.le s).trans (le_max_left (C.K₀ ^ s) (C.K₁ ^ s))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul h2s (le_max_left _ _) (Real.rpow_nonneg
    C.K₀_pos.le s) (mul_nonneg zero_le_two hmax2)) C.K₁_pos.le).trans (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
        (mul_nonneg (mul_nonneg zero_le_two C.K₁_pos.le) hmaxK)) hmax2))

private lemma one_le_printedBerghLofstromKappa {s : ℝ} (hs : 0 < s) (q : ℝ≥0∞) :
    1 ≤ printedBerghLofstromKappa C.K₀ C.K₁ s q :=
  (one_le_mul_of_one_le_of_one_le C.one_le_K₁
    (Real.one_le_rpow (by linarith [C.one_le_K₀]) hs.le)).trans
    (mul_two_rpow_s_le_printedBerghLofstromKappa C s q)

private lemma approxScaleENorm_add_le_explicit (s : ℝ) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (u v : C.SumType) :
    C.approxScaleENorm s τ (u + v) ≤ ENNReal.ofReal (C.K₁ * (2 * C.K₀) ^ s *
        if τ = ∞ ∨ 1 ≤ τ then 1 else (2 : ℝ) ^ (τ.toReal⁻¹ - 1)) *
      (C.approxScaleENorm s τ u + C.approxScaleENorm s τ v) := by
  have hc_pos : 0 < 2 * C.K₀ := mul_pos two_pos C.K₀_pos
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [true_or, ↓reduceIte, mul_one, C.approxScaleENorm_top]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_; have ht' : 0 < t / (2 * C.K₀) := div_pos ht hc_pos
    have hmul := mul_le_mul_of_nonneg_left (C.eFunctional_add_le_div t u v)
      (zero_le : 0 ≤ ENNReal.ofReal (t ^ s))
    rw [← mul_assoc, show ENNReal.ofReal (t ^ s) * ENNReal.ofReal C.K₁ =
        ENNReal.ofReal (C.K₁ * (2 * C.K₀) ^ s) * ENNReal.ofReal ((t / (2 * C.K₀)) ^ s) by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s), ← ENNReal.ofReal_mul
        (mul_nonneg C.K₁_pos.le (Real.rpow_nonneg hc_pos.le s)), Real.div_rpow ht.le hc_pos.le]
      congr 1; field_simp [(Real.rpow_pos_of_pos hc_pos s).ne'], mul_assoc, mul_add] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_iSup₂_of_le _ ht' le_rfl) (le_iSup₂_of_le _ ht' le_rfl)) zero_le)
  · simp only [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop]
    set p := τ.toReal; have hp : 0 < p := ENNReal.toReal_pos hτ0 hτtop
    let H (w : C.SumType) (t : ℝ) := ENNReal.ofReal (t ^ s) * C.eFunctional (t / (2 * C.K₀)) w
    have hHm (w : C.SumType) : Measurable (H w) :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
        ((C.measurable_eFunctional w).comp (measurable_id.div_const _))
    have hFG : Measurable (fun t : ℝ ↦ (H u t + H v t) ^ p) := ((hHm u).add (hHm v)).pow_const p
    have h1 : ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (u + v)) ^ p ∂TauCeti.multHaar ≤
        ENNReal.ofReal C.K₁ ^ p * ∫⁻ t, (H u t + H v t) ^ p ∂TauCeti.multHaar := by
      rw [← lintegral_const_mul _ hFG]; refine lintegral_mono_ae ?_
      filter_upwards [TauCeti.ae_pos_multHaar] with t _
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]; refine ENNReal.rpow_le_rpow ?_ hp.le
      exact (mul_le_mul_of_nonneg_left (C.eFunctional_add_le_div t u v) zero_le).trans_eq
        (by dsimp [H]; ring)
    have hlin1 := (ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hp).le).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one])
    have hscale (w : C.SumType) : (∫⁻ t, H w t ^ p ∂TauCeti.multHaar) ^ (1 / p) =
        ENNReal.ofReal ((2 * C.K₀) ^ s) * (∫⁻ t, (ENNReal.ofReal (t ^ s) *
          C.eFunctional t w) ^ p ∂TauCeti.multHaar) ^ (1 / p) := by
      have hHw : Measurable (fun t : ℝ ↦ (ENNReal.ofReal (t ^ s) * C.eFunctional t w) ^ p) :=
        ((ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)).mul
          (C.measurable_eFunctional w)).pow_const p
      have hl : ∫⁻ t, H w t ^ p ∂TauCeti.multHaar = ENNReal.ofReal ((2 * C.K₀) ^ s) ^ p *
          ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t w) ^ p ∂TauCeti.multHaar := by
        rw [← lintegral_const_mul _ hHw]; conv_lhs => rw [← TauCeti.map_multHaar_mul_left hc_pos,
          lintegral_map ((hHm w).pow_const p) (measurable_const_mul _)]
        refine lintegral_congr_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
        rw [show H w (2 * C.K₀ * t) = ENNReal.ofReal ((2 * C.K₀ * t) ^ s) * C.eFunctional t w
            by simp [H, mul_div_cancel_left₀ _ hc_pos.ne'], Real.mul_rpow hc_pos.le ht.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le s), mul_assoc,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      rw [hl, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    rcases le_or_gt 1 p with hp1 | hp1
    · have h1τ : 1 ≤ τ :=
        ENNReal.ofReal_one ▸ ENNReal.ofReal_toReal hτtop ▸ ENNReal.ofReal_le_ofReal hp1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr h1τ) h, mul_one]
      exact hlin1.trans ((mul_le_mul_of_nonneg_left ((ENNReal.lintegral_Lp_add_le
        (μ := TauCeti.multHaar) (hHm u).aemeasurable (hHm v).aemeasurable hp1).trans_eq
        (by rw [hscale u, hscale v, ← mul_add])) zero_le).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul C.K₁_pos.le]))
    · have hnot : ¬ (τ = ∞ ∨ 1 ≤ τ) := fun h ↦ h.elim hτtop fun h1 ↦ by
        linarith [show 1 ≤ p by simpa using ENNReal.toReal_mono hτtop h1]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have h2p : (2 : ℝ≥0∞) ^ (1 / p - 1) = ENNReal.ofReal ((2 : ℝ) ^ (p⁻¹ - 1)) := by
        rw [one_div, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
      refine hlin1.trans ((mul_le_mul_of_nonneg_left ((ENNReal.lintegral_Lp_add_le_of_le_one
        (μ := TauCeti.multHaar) (g := H v) (hHm u).aemeasurable hp.le hp1.le).trans_eq
        (by rw [hscale u, hscale v, ← mul_add, h2p])) zero_le).trans_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul C.K₁_pos.le, ← ENNReal.ofReal_mul
        (mul_nonneg C.K₁_pos.le (Real.rpow_nonneg zero_le_two _))]; congr 2; ring

private lemma approxScaleSpaceThetaQ_isQuasiNormedGroup_of_bound (hsep : C.IsSeparated)
    {θ : ℝ} (hθ0 : 0 < θ) {q : ℝ≥0∞} (hq0 : q ≠ 0) {K : ℝ} (hK1 : 1 ≤ K)
    (hadd : ∀ u v : C.SumType, C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (u + v) ≤
      ENNReal.ofReal K * (C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u +
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) v)) :
    NormedSpace.IsQuasiNormedGroup (ApproxScaleSpaceThetaQ C θ q) K := by
  have hQ := approxScaleSpaceThetaQ_isQuasiNormedGroup C hsep hθ0 hq0
  refine ⟨hK1, hQ.norm_nonneg, hQ.norm_eq_zero, hQ.norm_neg, fun x y ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (zero_le_one.trans hK1) (add_nonneg
      (hQ.norm_nonneg x) (hQ.norm_nonneg y))), ENNReal.ofReal_mul (zero_le_one.trans hK1),
    ENNReal.ofReal_add (hQ.norm_nonneg x) (hQ.norm_nonneg y),
    GroupCouple.ApproxScaleSpace.ofReal_norm, GroupCouple.ApproxScaleSpace.ofReal_norm,
    GroupCouple.ApproxScaleSpace.ofReal_norm, GroupCouple.ApproxScaleSpace.toSum_add]
  exact hadd x.toSum y.toSum

/-- For `1 ≤ τ = θ q`, `ApproxScaleSpaceThetaQ C θ q` has modulus `printedBerghLofstromKappa`. -/
theorem approxScaleSpaceThetaQ_isQuasiNormedGroup_printedBerghLofstromKappa (hsep : C.IsSeparated)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq : q = ∞ ∨ θ⁻¹ ≤ q.toReal) :
    NormedSpace.IsQuasiNormedGroup (ApproxScaleSpaceThetaQ C θ q)
      (printedBerghLofstromKappa C.K₀ C.K₁ (sOfTheta θ) q) := by
  have hq0 : q ≠ 0 := hq.elim (fun h ↦ h ▸ ENNReal.top_ne_zero)
    fun h0 h ↦ by simp [h] at h0; linarith [inv_pos.mpr hθ0]
  have h1τ : tauOfThetaQ θ q = ∞ ∨ 1 ≤ tauOfThetaQ θ q := hq.elim
    (fun h ↦ Or.inl (h ▸ tauOfThetaQ_top θ)) fun hinv ↦ Or.inr (by
      have hqtop : q ≠ ∞ := fun h ↦ by simp [h] at hinv; linarith [inv_pos.mpr hθ0]
      rw [tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqtop, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((mul_inv_cancel₀ hθ0.ne').symm ▸
        mul_le_mul_of_nonneg_left hinv hθ0.le))
  refine approxScaleSpaceThetaQ_isQuasiNormedGroup_of_bound C hsep hθ0 hq0
      (one_le_printedBerghLofstromKappa C (sOfTheta_pos hθ0 hθ1) q) fun u v ↦ ?_
  have hadd := approxScaleENorm_add_le_explicit C (sOfTheta θ) (tauOfThetaQ_ne_zero hθ0 hq0) u v
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1τ h, mul_one] at hadd
  exact hadd.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_two_rpow_s_le_printedBerghLofstromKappa C _ q)) zero_le)

/-- For `1 ≤ q` (`0 < θ < 1`), `ApproxScaleSpaceThetaQ C θ q` is a quasi-normed Abelian group
with modulus `2 ^ sOfTheta θ * printedBerghLofstromKappa C.K₀ C.K₁ (sOfTheta θ) q`. -/
theorem approxScaleSpaceThetaQ_isQuasiNormedGroup_rpow_printedBerghLofstromKappa
    (hsep : C.IsSeparated) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq1 : 1 ≤ q) :
    NormedSpace.IsQuasiNormedGroup (ApproxScaleSpaceThetaQ C θ q)
      (2 ^ sOfTheta θ * printedBerghLofstromKappa C.K₀ C.K₁ (sOfTheta θ) q) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'; have hs := sOfTheta_pos hθ0 hθ1
  have h2s : (1 : ℝ) ≤ 2 ^ sOfTheta θ := Real.one_le_rpow one_le_two hs.le
  have h1κ := one_le_printedBerghLofstromKappa C hs q
  refine approxScaleSpaceThetaQ_isQuasiNormedGroup_of_bound C hsep hθ0 hq0
      (one_le_mul_of_one_le_of_one_le h2s h1κ) fun u v ↦ ?_
  refine (approxScaleENorm_add_le_explicit C (sOfTheta θ) (tauOfThetaQ_ne_zero hθ0 hq0) u v).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  split_ifs with h1τ
  · rw [mul_one]; exact (mul_two_rpow_s_le_printedBerghLofstromKappa C _ q).trans
      (le_mul_of_one_le_left (zero_le_one.trans h1κ) h2s)
  · have hqtop : q ≠ ∞ := fun htop ↦ h1τ (Or.inl (htop ▸ tauOfThetaQ_top θ))
    have hexp : (tauOfThetaQ θ q).toReal⁻¹ - 1 ≤ sOfTheta θ := by
      rw [tauOfThetaQ_toReal hθ0.le hqtop, mul_inv, ← sOfTheta_add_one hθ0.ne']
      linarith [mul_le_of_le_one_right (by linarith : 0 ≤ sOfTheta θ + 1)
        (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hqtop hq1))]
    exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
      (mul_nonneg C.K₁_pos.le (Real.rpow_nonneg (mul_pos two_pos C.K₀_pos).le
        (sOfTheta θ)))).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
          (mul_two_rpow_s_le_printedBerghLofstromKappa C _ q) (Real.rpow_nonneg zero_le_two _))

end ApproxScaleThetaQ

/-! ### 3. Theorem 2.1 proof chain, non-density at `τ = ∞`, and exact sharpness -/

section Theorem21
variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-- Equation `\eqref{inq0001}` (`L251–257`): Bergh–Löfström `K_2` intersection estimate. -/
theorem kTwoMethodENorm_interToSum_le_printedNormFactorBL {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq : q ≠ 0) (x : C.InterType) :
    C.kTwoMethodENorm θ q (C.interToSum x) ≤ ENNReal.ofReal (printedNormFactorBL θ q)⁻¹ *
      ENNReal.ofReal (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by
  refine (C.kTwoMethodENorm_interToSum_le hθ0 hθ1 hq x).trans_eq ?_
  congr 2; rw [printedNormFactorBL_apply]; split_ifs with hqtop; · norm_num
  have hp := ENNReal.toReal_pos hq hqtop; have h1θ := sub_pos.mpr hθ1
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]

/-- Exact Tonelli identity (`L269–279`) for `0 < q < ∞` (showing the true `θ⁻¹` factor). -/
theorem kInfMethodENorm_rpow_eq_approxScaleENorm_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (u : C.SumType) :
    C.kInfMethodENorm θ q u ^ q.toReal = ENNReal.ofReal θ⁻¹ *
      C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u ^ (θ * q.toReal) := by
  rw [sOfTheta_apply, tauOfThetaQ_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqtop]
  exact C.kInfMethodENorm_rpow_eq_approxScaleENorm hθ0 hθ1 hq0 hqtop u

/-- Exact `q = ∞` Tonelli duality in `(sOfTheta θ, tauOfThetaQ θ ∞)` notation. -/
theorem kInfMethodENorm_top_eq_approxScaleENorm_theta {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (u : C.SumType) :
    C.kInfMethodENorm θ ∞ u = C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ ∞) u ^ θ := by
  rw [sOfTheta_apply, tauOfThetaQ_top]; exact C.kInfMethodENorm_top_eq_approxScaleENorm hθ0 hθ1 u

/-- Equation `\eqref{inqK1}` (`L282–284`): pointwise equivalence `K_∞ ≤ K_2 ≤ √2 K_∞`. -/
theorem kInf_equiv_kTwo (t θ : ℝ) (q : ℝ≥0∞) (u : C.SumType) :
    (C.kInfFunctional t u ≤ C.kTwoFunctional t u ∧
      C.kTwoFunctional t u ≤ ENNReal.ofReal (Real.sqrt 2) * C.kInfFunctional t u) ∧
    (C.kInfMethodENorm θ q u ≤ C.kTwoMethodENorm θ q u ∧
      C.kTwoMethodENorm θ q u ≤ ENNReal.ofReal (Real.sqrt 2) * C.kInfMethodENorm θ q u) :=
  ⟨⟨C.kInfFunctional_le_kTwoFunctional t u, C.kTwoFunctional_le_sqrt_two_mul_kInfFunctional t u⟩,
    ⟨C.kInfMethodENorm_le_kTwoMethodENorm θ q u,
      C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ q u⟩⟩

/-- Lower equivalence `approxScaleENorm ^ θ ≤ c * kTwoMethodENorm` (`L292–331`). -/
theorem approxScaleENorm_rpow_le_kTwoMethodENorm_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (u : C.SumType) :
    C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u ^ θ ≤
      ENNReal.ofReal (if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹) * C.kTwoMethodENorm θ q u := by
  rw [sOfTheta_apply, tauOfThetaQ_apply]
  exact C.approxScaleENorm_rpow_le_kTwoMethodENorm hθ0 hθ1 hq0 u

/-- Upper equivalence `kTwoMethodENorm ≤ c * approxScaleENorm ^ θ` (`L298–331`). -/
theorem kTwoMethodENorm_rpow_le_approxScaleENorm_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (u : C.SumType) :
    C.kTwoMethodENorm θ q u ≤
      ENNReal.ofReal (Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else θ ^ (-q.toReal⁻¹))) *
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u ^ θ := by
  rw [sOfTheta_apply, tauOfThetaQ_apply]
  exact C.kTwoMethodENorm_rpow_le_approxScaleENorm hθ0 hθ1 hq0 u

/-- Equations `\eqref{20.5}` and `\eqref{inqeqvintBes1}` (`L292–312`) for `0 < q < ∞`. -/
theorem approxScale_kTwo_rpow_equiv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (u : C.SumType) :
    ENNReal.ofReal θ⁻¹ * C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u ^ (θ * q.toReal) ≤
      C.kTwoMethodENorm θ q u ^ q.toReal ∧
    C.kTwoMethodENorm θ q u ^ q.toReal ≤ ENNReal.ofReal (2 ^ (q.toReal / 2) * θ⁻¹) *
      C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u ^ (θ * q.toReal) := by
  have hp := ENNReal.toReal_pos hq0 hqtop
  have hid := kInfMethodENorm_rpow_eq_approxScaleENorm_theta_q C hθ0 hθ1 hq0 hqtop u
  refine ⟨hid ▸ ENNReal.rpow_le_rpow (C.kInfMethodENorm_le_kTwoMethodENorm θ q u) hp.le, ?_⟩
  have hup := ENNReal.rpow_le_rpow (C.kTwoMethodENorm_le_sqrt_two_mul_kInfMethodENorm θ q u) hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hid, ← mul_assoc,
    ENNReal.ofReal_rpow_of_pos (Real.sqrt_pos.mpr two_pos), Real.sqrt_eq_rpow,
    ← Real.rpow_mul zero_le_two, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at hup
  simpa only [one_div_mul_eq_div] using hup

/-- Isomorphism `ApproxScaleSpaceThetaQ C θ q ≃+ C.KTwoSpace θ q` (`\eqref{main}`, `L314–316`). -/
def approxScaleEquivKTwoThetaQ {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) :
    ApproxScaleSpaceThetaQ C θ q ≃+ C.KTwoSpace θ q where
  toFun x := ⟨x.toSum, by
    have h := C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq0
    rw [← sOfTheta_apply, ← tauOfThetaQ_apply] at h; exact h ▸ x.mem⟩
  invFun y := ⟨y.toSum, by
    have h := C.approxScaleSubgroup_eq_kTwoSubgroup hθ0 hθ1 hq0
    rw [← sOfTheta_apply, ← tauOfThetaQ_apply] at h; exact h.symm ▸ y.mem⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl
@[simp] theorem toSum_approxScaleEquivKTwoThetaQ {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (x : ApproxScaleSpaceThetaQ C θ q) :
    (approxScaleEquivKTwoThetaQ C hθ0 hθ1 hq0 x).toSum = x.toSum := by rfl
@[simp] theorem toSum_approxScaleEquivKTwoThetaQ_symm {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℝ≥0∞} (hq0 : q ≠ 0) (y : C.KTwoSpace θ q) :
    ((approxScaleEquivKTwoThetaQ C hθ0 hθ1 hq0).symm y).toSum = y.toSum := by rfl

/-- Bound `\eqref{inq0002}` (`L334–341`) on `‖x‖_{ℬ_τ^s}^θ` for `x ∈ InterType`. -/
theorem approxScaleENorm_interToSum_rpow_theta_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (x : C.InterType) :
    C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (C.interToSum x) ^ θ ≤
      ENNReal.ofReal (if q = ∞ then 1 else (q.toReal * (1 - θ)) ^ (-q.toReal⁻¹)) *
        ENNReal.ofReal (‖C.interFst x‖ ^ (1 - θ) * ‖C.interSnd x‖ ^ θ) := by
  have hs := sOfTheta_pos hθ0 hθ1; have hτ := tauOfThetaQ_ne_zero hθ0 hq0
  have h0nn := C.quasi₀.norm_nonneg (C.interFst x)
  have h1nn := C.quasi₁.norm_nonneg (C.interSnd x)
  refine (ENNReal.rpow_le_rpow (C.approxScaleENorm_interToSum_le hs hτ x) hθ0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg h0nn _) h1nn) hθ0.le, Real.mul_rpow (Real.rpow_nonneg h0nn _)
      h1nn, ← Real.rpow_mul h0nn, sOfTheta_apply, div_mul_cancel₀ _ hθ0.ne']
  congr 1; rcases eq_or_ne q ∞ with rfl | hqtop; · simp
  have hτtop := tauOfThetaQ_ne_top (θ := θ) hqtop; have hp := ENNReal.toReal_pos hq0 hqtop
  have h1θ := sub_pos.mpr hθ1; simp only [hqtop, hτtop, ↓reduceIte]
  have hpos : 0 < (tauOfThetaQ θ q).toReal * ((1 - θ) / θ) :=
    mul_pos (ENNReal.toReal_pos hτ hτtop) (sOfTheta_apply θ ▸ hs)
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos _), ← Real.rpow_mul hpos.le,
    tauOfThetaQ_toReal hθ0.le hqtop]
  congr 1; rw [show θ * q.toReal * ((1 - θ) / θ) = q.toReal * (1 - θ) by field_simp [hθ0.ne'],
    show -(θ * q.toReal)⁻¹ * θ = -q.toReal⁻¹ by field_simp [hθ0.ne', hp.ne']]

/-- Scaled `K_2` lower estimate (`L344–361`) for all `t > 0`. -/
theorem rpow_neg_theta_mul_kTwoFunctional_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq : q ≠ 0) {t : ℝ} (ht : 0 < t) (u : C.SumType) :
    ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t u ≤
      ENNReal.ofReal (printedNormFactorBL θ q) * C.kTwoMethodENorm θ q u := by
  have h1θ := sub_pos.mpr hθ1; rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [printedNormFactorBL_apply, C.kTwoMethodENorm_def]
    simp only [↓reduceIte, ENNReal.ofReal_one, one_mul, ENNReal.top_ne_zero]
    exact le_iSup₂_of_le t ht le_rfl
  · set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq hqtop
    have hB : 0 < p * θ * (1 - θ) := by positivity
    have hlin_le : ENNReal.ofReal (t ^ (-θ * p) * (p * θ * (1 - θ))⁻¹) *
          C.kTwoFunctional t u ^ p ≤
        ∫⁻ v, (ENNReal.ofReal (v ^ (-θ)) * C.kTwoFunctional v u) ^ p ∂TauCeti.multHaar := by
      rw [← lintegral_rpow_neg_theta_min_one_div hθ0 hθ1 hp ht,
        ← lintegral_mul_const _ (by fun_prop)]
      refine lintegral_mono_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with v hv
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]; refine ENNReal.rpow_le_rpow ?_ hp.le
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hv.le _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (C.min_mul_kTwoFunctional_le ht hv.le u) zero_le
    have hr := ENNReal.rpow_le_rpow (by
      have hpow : (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t u) ^ p =
          ENNReal.ofReal (p * θ * (1 - θ)) *
            (ENNReal.ofReal (t ^ (-θ * p) * (p * θ * (1 - θ))⁻¹) * C.kTwoFunctional t u ^ p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht (-θ)), ← Real.rpow_mul ht.le,
          ← mul_assoc, ← ENNReal.ofReal_mul hB.le]; congr 2; field_simp [hB.ne']
      rw [hpow, C.kTwoMethodENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hqtop, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      exact mul_le_mul_of_nonneg_left hlin_le zero_le
        : (ENNReal.ofReal (t ^ (-θ)) * C.kTwoFunctional t u) ^ p ≤
          ENNReal.ofReal (p * θ * (1 - θ)) * C.kTwoMethodENorm θ q u ^ p) (one_div_pos.mpr hp).le
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos hB, one_div] at hr
    simpa only [printedNormFactorBL_apply, hqtop, ↓reduceIte] using hr

/-- Embed `C.InterType` additively into `C.ApproxScaleSpace s τ` for `0 < s` and `τ ≠ 0`. -/
def interToApproxScale (s : ℝ) (τ : ℝ≥0∞) (hs : 0 < s) (hτ : τ ≠ 0) :
    C.InterType →+ C.ApproxScaleSpace s τ where
  toFun x := ⟨C.interToSum x, C.mem_approxScaleSubgroup_iff.mpr
    ((C.approxScaleENorm_interToSum_le hs hτ x).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))⟩
  map_zero' := GroupCouple.ApproxScaleSpace.ext (map_zero C.interToSum)
  map_add' x y := GroupCouple.ApproxScaleSpace.ext (map_add C.interToSum x y)
@[simp] theorem toSum_interToApproxScale {s : ℝ} {τ : ℝ≥0∞} (hs : 0 < s) (hτ : τ ≠ 0)
    (x : C.InterType) : (interToApproxScale C s τ hs hτ x).toSum = C.interToSum x := by rfl

/-- Finiteness of `C.eFunctionalStrict t x.toSum` and `C.eFunctional t x.toSum`. -/
theorem eFunctionalStrict_lt_top_of_mem {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ}
    (ht : 0 < t) (x : C.ApproxScaleSpace s τ) :
    C.eFunctionalStrict t x.toSum < ∞ ∧ C.eFunctional t x.toSum < ∞ := by
  have hJ := (C.eFunctionalStrict_le_approxScaleENorm hs hτ ht x.toSum).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (C.mem_approxScaleSubgroup_iff.mp x.mem))
  have hE : C.eFunctionalStrict t x.toSum < ∞ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht s)).ne'] at hJ
    exact lt_irrefl ∞ hJ
  exact ⟨hE, (C.eFunctional_le_eFunctionalStrict t x.toSum).trans_lt hE⟩

/-- Sharp Jackson inequality `\eqref{jackson}` (`L220–224`) on `C.ApproxScaleSpace s τ`. -/
theorem jackson_approxScaleSpace {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ} (ht : 0 < t)
    (x : C.ApproxScaleSpace s τ) :
    ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t x.toSum ≤
        ENNReal.ofReal (sharpJacksonConst s τ) * ENNReal.ofReal ‖x‖ ∧
      t ^ s * (C.eFunctionalStrict t x.toSum).toReal ≤ sharpJacksonConst s τ * ‖x‖ ∧
      t ^ s * (C.eFunctional t x.toSum).toReal ≤ sharpJacksonConst s τ * ‖x‖ := by
  have hJ : ENNReal.ofReal (t ^ s) * C.eFunctionalStrict t x.toSum ≤
      ENNReal.ofReal (sharpJacksonConst s τ) * ENNReal.ofReal ‖x‖ := by
    rw [GroupCouple.ApproxScaleSpace.ofReal_norm, sharpJacksonConst_apply]
    exact C.eFunctionalStrict_le_approxScaleENorm hs hτ ht x.toSum
  have hfin := eFunctionalStrict_lt_top_of_mem C hs hτ ht x
  have hreal : t ^ s * (C.eFunctionalStrict t x.toSum).toReal ≤ sharpJacksonConst s τ * ‖x‖ := by
    rwa [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sharpJacksonConst_pos hs hτ).le
        ((GroupCouple.ApproxScaleSpace.norm_def x) ▸ ENNReal.toReal_nonneg)),
      ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s),
      ENNReal.ofReal_mul (sharpJacksonConst_pos hs hτ).le, ENNReal.ofReal_toReal hfin.1.ne]
  exact ⟨hJ, hreal, (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.1.ne
    (C.eFunctional_le_eFunctionalStrict t x.toSum)) (Real.rpow_nonneg ht.le s)).trans hreal⟩

private lemma norm_interToApproxScale_le_sharpBernstein {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞}
    (hτ : τ ≠ 0) (x : C.InterType) :
    ‖interToApproxScale C s τ hs hτ x‖ ≤
      sharpBernsteinConst s τ * (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) := by
  have hB := C.approxScaleENorm_interToSum_le hs hτ x
  rw [← sharpBernsteinConst_apply, ← toSum_interToApproxScale C hs hτ x,
    ← GroupCouple.ApproxScaleSpace.ofReal_norm] at hB
  rwa [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sharpBernsteinConst_pos hs hτ).le
      (mul_nonneg (Real.rpow_nonneg (C.quasi₀.norm_nonneg _) s) (C.quasi₁.norm_nonneg _))),
    ENNReal.ofReal_mul (sharpBernsteinConst_pos hs hτ).le]

/-- Sharp bilateral Bernstein–Jackson chain `\eqref{bernstein}` (`L215–218`) on `C.InterType`. -/
theorem bilateral_bernstein_jackson {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) {t : ℝ}
    (ht : 0 < t) (x : C.InterType) :
    t ^ s * (C.eFunctionalStrict t (C.interToSum x)).toReal ≤
        sharpJacksonConst s τ * ‖interToApproxScale C s τ hs hτ x‖ ∧
      sharpJacksonConst s τ * ‖interToApproxScale C s τ hs hτ x‖ ≤
        ‖C.interFst x‖ ^ s * ‖C.interSnd x‖ ∧
      sharpJacksonConst s τ * ‖interToApproxScale C s τ hs hτ x‖ ≤
        Real.sqrt 2 * (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) := by
  have hJ := (jackson_approxScaleSpace C hs hτ ht (interToApproxScale C s τ hs hτ x)).2.1
  rw [toSum_interToApproxScale] at hJ
  have hprod_nn := mul_nonneg (Real.rpow_nonneg (C.quasi₀.norm_nonneg (C.interFst x)) s)
    (C.quasi₁.norm_nonneg (C.interSnd x))
  have hJB := (mul_le_mul_of_nonneg_left (norm_interToApproxScale_le_sharpBernstein C hs hτ x)
    (sharpJacksonConst_pos hs hτ).le).trans_eq (by
      rw [← mul_assoc, sharpJacksonConst_mul_sharpBernsteinConst hs hτ, one_mul])
  exact ⟨hJ, hJB, hJB.trans (le_mul_of_one_le_left hprod_nn
    (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)))⟩

/-- Valid printed-constant Jackson inequality (`τ = ∞` or `τ.toReal * (s + 1) ≤ 1`). -/
theorem printed_jackson_of_le_one {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    (hle : τ = ∞ ∨ τ.toReal * (s + 1) ≤ 1) {t : ℝ} (ht : 0 < t)
    (x : C.ApproxScaleSpace s τ) :
    t ^ s * (C.eFunctionalStrict t x.toSum).toReal ≤ printedCConst s τ * ‖x‖ := by
  refine (jackson_approxScaleSpace C hs hτ ht x).2.1.trans (mul_le_mul_of_nonneg_right ?_
    ((GroupCouple.ApproxScaleSpace.norm_def x) ▸ ENNReal.toReal_nonneg))
  rcases eq_or_ne τ ∞ with rfl | htop; · simp [sharpJacksonConst_apply, printedCConst_apply]
  exact le_of_not_gt ((printedCConst_lt_sharpJacksonConst_iff hs hτ htop).not.mpr
    (not_lt_of_ge (hle.resolve_left htop)))

/-- Valid printed-constant Bernstein inequality (`τ = ∞` or `1 ≤ τ.toReal * (s + 1)`). -/
theorem printed_bernstein_of_one_le {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    (hle : τ = ∞ ∨ 1 ≤ τ.toReal * (s + 1)) (x : C.InterType) :
    printedCConst s τ * ‖interToApproxScale C s τ hs hτ x‖ ≤
      ‖C.interFst x‖ ^ s * ‖C.interSnd x‖ := by
  have hB := norm_interToApproxScale_le_sharpBernstein C hs hτ x
  have hprod_nn := mul_nonneg (Real.rpow_nonneg (C.quasi₀.norm_nonneg (C.interFst x)) s)
    (C.quasi₁.norm_nonneg (C.interSnd x))
  rcases eq_or_ne τ ∞ with rfl | htop
  · simpa [printedCConst_apply, sharpBernsteinConst_apply] using hB
  exact ((mul_le_mul_of_nonneg_left hB (printedCConst_pos hs hτ).le).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right (printedCConst_mul_sharpBernsteinConst_le_one hs hτ htop
      (hle.resolve_left htop)) hprod_nn).trans_eq (one_mul _))

/-! #### Non-density at `τ = ∞` and uniqueness on sequential quasi-closure (`L219`) -/

/-- Non-density of `InterType` in `ApproxScaleSpace s ∞` (`L219`) on `(ℕ, Measure.count)`. -/
theorem nonDense_interType_approxScaleSpace_top {s : ℝ} (hs : 0 < s) :
    let C := lebesgueZeroInfCouple ℕ ℝ Measure.count
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    ∃ x : C.ApproxScaleSpace s ∞,
      (∀ g : C.InterType, 1 ≤ ‖x - interToApproxScale C s ∞ hs ENNReal.top_ne_zero g‖) ∧
      ¬ ∃ u : ℕ → C.InterType,
        NormedSpace.QuasiTendsto
          (fun n ↦ interToApproxScale C s ∞ hs ENNReal.top_ne_zero (u n)) x := by
  intro C; have hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
  let f : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-s)
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ Real.rpow_nonneg (by positivity) _
  have hf_inf : eLpInfFun Measure.count f < ∞ := by
    rw [eLpInfFun_def]; exact (essSup_le_of_ae_le 1 (ae_of_all _ fun n ↦ ENNReal.ofReal_le_one.mpr
      ((Real.norm_of_nonneg (hf_nn n)).symm ▸ Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith) (neg_nonpos.mpr hs.le)))).trans_lt ENNReal.one_lt_top
  let fInf : LInfSpace ℕ ℝ Measure.count hA := LInfSpace.ofMeasFun measurable_from_top hf_inf
  have hf_approx : C.sndToSum fInf ∈ C.approxScaleSubgroup s ∞ := by
    rw [C.mem_approxScaleSubgroup_iff, C.approxScaleENorm_top]
    refine (iSup₂_le fun t (ht : 0 < t) ↦ ?_).trans_lt ENNReal.one_lt_top
    let f₀ : ℕ → ℝ := fun n ↦ if n < Nat.floor t then f n else 0
    let f₁ : ℕ → ℝ := fun n ↦ if n < Nat.floor t then 0 else f n
    have hf₀_zero : eLpZeroFun Measure.count f₀ ≤ ENNReal.ofReal t := by
      rw [eLpZeroFun_def]
      refine (measure_mono fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by_contra fun h ↦
        absurd (ite_eq_right_iff.mpr fun h' ↦ absurd h' h) (by simpa [f₀] using hn)))).trans ?_
      rw [Measure.count_apply_finset, Finset.card_range, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le ht.le)
    have hf₁_inf : eLpInfFun Measure.count f₁ ≤ ENNReal.ofReal (t ^ (-s)) := by
      rw [eLpInfFun_def]; refine essSup_le_of_ae_le _ (ae_of_all _ fun n ↦
        ENNReal.ofReal_le_ofReal ?_)
      dsimp only [f₁]; split_ifs with hlt; · rw [norm_zero]; exact Real.rpow_nonneg ht.le _
      have : ((Nat.floor t : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (not_lt.mp hlt)
      exact (Real.norm_of_nonneg (hf_nn n)).symm ▸ Real.rpow_le_rpow_of_nonpos ht
        (by linarith [Nat.lt_floor_add_one t]) (neg_nonpos.mpr hs.le)
    let g₀ := L0Space.ofMeasFun measurable_from_top (hf₀_zero.trans_lt ENNReal.ofReal_lt_top)
    let g₁ : LInfSpace ℕ ℝ Measure.count hA :=
      LInfSpace.ofMeasFun measurable_from_top (hf₁_inf.trans_lt ENNReal.ofReal_lt_top)
    have hsum : C.fstToSum g₀ + C.sndToSum g₁ = C.sndToSum fInf := Subtype.ext (by
      simp only [C, fInf, g₀, g₁, AddSubgroup.coe_add, C.coe_fstToSum, C.coe_sndToSum,
        lebesgueZeroInfCouple_embed₀_apply, lebesgueZeroInfCouple_embed₁_apply,
        L0Space.toAEMeasFun_ofMeasFun, LInfSpace.toAEMeasFun_ofMeasFun, AEMeasFun.mk_add,
        AEMeasFun.mk_eq_mk_iff]
      exact ae_of_all _ fun n ↦ by dsimp [f₀, f₁]; split_ifs <;> ring)
    have hg₀ : ‖g₀‖ ≤ t := (ENNReal.ofReal_le_ofReal_iff ht.le).mp
      (by dsimp only [g₀]; rwa [L0Space.ofReal_norm_ofMeasFun])
    have hg₁ : ENNReal.ofReal ‖g₁‖ ≤ ENNReal.ofReal (t ^ (-s)) := by
      dsimp only [g₁]; rwa [LInfSpace.ofReal_norm_ofMeasFun]
    exact (mul_le_mul_of_nonneg_left ((C.eFunctional_le_of_decomp hsum hg₀).trans hg₁)
      zero_le).trans_eq (by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s),
        ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one])
  let x : C.ApproxScaleSpace s ∞ := ⟨C.sndToSum fInf, hf_approx⟩
  have hcount_all : ∀ {P : ℕ → Prop}, (∀ᵐ k ∂Measure.count, P k) → ∀ k, P k := fun h k ↦
    by_contra fun hk ↦ not_le_of_gt (zero_lt_one' ℝ≥0∞) ((Measure.count_singleton k).symm.trans_le
      ((measure_mono (singleton_subset_iff.mpr hk)).trans_eq (ae_iff.mp h)))
  have hfin_rep : ∀ h : L0Space ℕ ℝ Measure.count, {k : ℕ | h.toAEMeasFun.rep k ≠ 0}.Finite :=
    fun h ↦ by rw [← Measure.count_apply_lt_top (s := {k : ℕ | h.toAEMeasFun.rep k ≠ 0}),
      ← eLpZeroFun_def, ← eLpZero_rep, ← L0Space.ofReal_norm]; exact ENNReal.ofReal_lt_top
  have hge1 : ∀ g : C.InterType, 1 ≤ ‖x - interToApproxScale C s ∞ hs ENNReal.top_ne_zero g‖ := by
    intro g; let φ := (C.interFst g).toAEMeasFun.rep; have hS_fin := hfin_rep (C.interFst g)
    let S := hS_fin.toFinset
    have hE_lower (n : ℕ) : ENNReal.ofReal ((((n : ℝ) + 1) / ((S.card : ℝ) + (n : ℝ) + 2)) ^ s) ≤
        C.approxScaleENorm s ∞ (x - interToApproxScale C s ∞ hs ENNReal.top_ne_zero g).toSum := by
      let t : ℝ := (n : ℝ) + 1; have ht : 0 < t := by positivity
      have hE_t : ENNReal.ofReal (((S.card : ℝ) + (n : ℝ) + 2) ^ (-s)) ≤
          C.eFunctional t (x - interToApproxScale C s ∞ hs ENNReal.top_ne_zero g).toSum := by
        rw [C.eFunctional_def]; refine le_iInf fun h₀ ↦ le_iInf fun h₁ ↦ le_iInf fun hsum ↦
          le_iInf fun hh₀ ↦ ?_
        let ψ₀ := h₀.toAEMeasFun.rep; let ψ₁ := h₁.toAEMeasFun.rep
        have hT₀_fin := hfin_rep h₀; let T₀ := hT₀_fin.toFinset
        have hT₀_card : T₀.card ≤ n + 1 := by
          rw [← Nat.cast_le (α := ℝ)]; push_cast; rw [← ENNReal.ofReal_le_ofReal_iff ht.le,
            ENNReal.ofReal_natCast, ← Measure.count_apply_finite _ hT₀_fin, ← eLpZeroFun_def,
            ← eLpZero_rep, ← L0Space.ofReal_norm]; exact ENNReal.ofReal_le_ofReal hh₀
        obtain ⟨m, hm_range, hm_not⟩ : ∃ m ∈ Finset.range (S.card + n + 2), m ∉ S ∪ T₀ := by
          by_contra! hall; have := (Finset.card_le_card hall).trans (Finset.card_union_le S T₀)
          rw [Finset.card_range] at this; omega
        have hsum_ae : ψ₀ + ψ₁ =ᵐ[Measure.count] f - φ := by
          rw [← AEMeasFun.mk_eq_mk_iff (hf := measurable_from_top) (hg := measurable_from_top),
            ← AEMeasFun.mk_add (hf := measurable_from_top) (hg := measurable_from_top),
            AEMeasFun.mk_rep, AEMeasFun.mk_rep]
          have hval := congrArg Subtype.val hsum
          simp only [C, x, fInf, AddSubgroup.coe_add, AddSubgroup.coe_sub, C.coe_fstToSum,
            C.coe_sndToSum, lebesgueZeroInfCouple_embed₀_apply,
            lebesgueZeroInfCouple_embed₁_apply, GroupCouple.ApproxScaleSpace.toSum_sub,
            toSum_interToApproxScale, C.interToSum_apply, LInfSpace.toAEMeasFun_ofMeasFun] at hval
          rw [hval, ← AEMeasFun.mk_rep (C.interFst g).toAEMeasFun, AEMeasFun.mk_sub]
        have hφ_m : φ m = 0 := by_contra fun h ↦
          hm_not (Finset.mem_union_left _ (hS_fin.mem_toFinset.mpr h))
        have hψ₀_m : ψ₀ m = 0 := by_contra fun h ↦
          hm_not (Finset.mem_union_right _ (hT₀_fin.mem_toFinset.mpr h))
        have hψ₁_m : ψ₁ m = f m := by simpa only [Pi.add_apply, Pi.sub_apply, hψ₀_m, zero_add,
          hφ_m, sub_zero] using hcount_all hsum_ae m
        have hbd_m : ENNReal.ofReal ‖ψ₁ m‖ ≤ ENNReal.ofReal ‖h₁‖ := by
          rw [LInfSpace.ofReal_norm, eLpInf_rep, eLpInfFun_def]
          exact hcount_all (ENNReal.ae_le_essSup (fun k ↦ ENNReal.ofReal ‖ψ₁ k‖)
            (μ := Measure.count)) m
        refine (ENNReal.ofReal_le_ofReal ?_).trans hbd_m
        have hm_le : (m : ℝ) + 1 ≤ ((S.card + n + 2 : ℕ) : ℝ) :=
          by exact_mod_cast (Finset.mem_range.mp hm_range : m < S.card + n + 2)
        push_cast at hm_le; rw [hψ₁_m, Real.norm_of_nonneg (hf_nn m)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hs.le)
      refine le_trans (le_of_eq (by rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s),
        Real.div_rpow ht.le (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]))
        ((mul_le_mul_of_nonneg_left hE_t zero_le).trans ?_)
      rw [C.approxScaleENorm_top]; exact le_iSup₂_of_le t ht le_rfl
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((S.card : ℝ) + (n : ℝ) + 2)) atTop (𝓝 1) :=
      (sub_zero (1 : ℝ) ▸ tendsto_const_nhds.sub (tendsto_const_nhds (x := (S.card : ℝ) + 1)
        |>.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := (S.card : ℝ) + 2))))).congr fun n ↦ by
        field_simp [(by positivity : (S.card : ℝ) + (n : ℝ) + 2 ≠ 0)]; ring
    have hnn : 0 ≤ ‖x - interToApproxScale C s ∞ hs ENNReal.top_ne_zero g‖ := by
      rw [GroupCouple.ApproxScaleSpace.norm_def]; exact ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_le_ofReal_iff hnn, ENNReal.ofReal_one,
      GroupCouple.ApproxScaleSpace.ofReal_norm]
    exact le_of_tendsto' (ENNReal.ofReal_one ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.one_rpow s ▸ (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp
        hdiv)) hE_lower
  refine ⟨x, hge1, ?_⟩; rintro ⟨u, hu⟩; rw [NormedSpace.quasiTendsto_iff] at hu
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) (1 / 2) (by norm_num); specialize hN N le_rfl
  have hQ := GroupCouple.ApproxScaleSpace.isQuasiNormedGroup
    (isSeparated_lebesgueZeroInfCouple ℕ ℝ Measure.count hA) ENNReal.top_ne_zero (s := s)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hQ.norm_nonneg _), hQ.norm_sub_rev] at hN
  linarith [hge1 (u N)]

/-- Uniqueness on the sequential quasi-closure of `InterType` in `ApproxScaleSpace s τ`. -/
theorem eq_on_quasiClosure_of_eq_on_interType {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {Φ₁ Φ₂ : C.ApproxScaleSpace s τ → Y}
    (hΦ₁ : ∀ (u : ℕ → C.ApproxScaleSpace s τ) (l : C.ApproxScaleSpace s τ),
      NormedSpace.QuasiTendsto u l → Tendsto (fun n ↦ Φ₁ (u n)) atTop (𝓝 (Φ₁ l)))
    (hΦ₂ : ∀ (u : ℕ → C.ApproxScaleSpace s τ) (l : C.ApproxScaleSpace s τ),
      NormedSpace.QuasiTendsto u l → Tendsto (fun n ↦ Φ₂ (u n)) atTop (𝓝 (Φ₂ l)))
    (heq : ∀ g : C.InterType,
      Φ₁ (interToApproxScale C s τ hs hτ g) = Φ₂ (interToApproxScale C s τ hs hτ g))
    {x : C.ApproxScaleSpace s τ} (hx : ∃ u : ℕ → C.InterType,
      NormedSpace.QuasiTendsto (fun n ↦ interToApproxScale C s τ hs hτ (u n)) x) :
    Φ₁ x = Φ₂ x :=
  tendsto_nhds_unique (hΦ₁ _ x hx.choose_spec)
    ((hΦ₂ _ x hx.choose_spec).congr fun _ ↦ (heq _).symm)

/-! #### Exact sharpness for ALL `0 < s` and `0 < τ ≤ ∞` (`L383`) -/

private lemma lintegral_Iic_one_rpow_multHaar {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Iic (1 : ℝ), ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar = ENNReal.ofReal α⁻¹ := by
  rw [← TauCeti.map_volume_exp, setLIntegral_map measurableSet_Iic (by fun_prop)
      Real.measurable_exp, show Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 from by
        ext x; simp [Real.exp_le_one_iff]]
  simp_rw [fun x : ℝ ↦ show ENNReal.ofReal (Real.exp x ^ α) = ENNReal.ofReal (Real.exp (α * x))
    by rw [← Real.exp_mul, mul_comm]]
  exact TauCeti.lintegral_Iic_ofReal_exp_mul hα

/-- Sharpness of Jackson and Bernstein constants for ALL `0 < s`, `0 < τ ≤ ∞`. -/
theorem bilateral_sharpness_all {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0) :
    let C := lebesgueZeroInfCouple Unit ℝ (Measure.dirac ())
      (NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ)
    ∃ x : C.InterType,
      ‖C.interFst x‖ = 1 ∧ ‖C.interSnd x‖ = 1 ∧
      (∀ t : ℝ, 0 < t → C.eFunctionalStrict t (C.interToSum x) = if t ≤ 1 then 1 else 0) ∧
      C.approxScaleENorm s τ (C.interToSum x) = ENNReal.ofReal (sharpBernsteinConst s τ) ∧
      ENNReal.ofReal ((1 : ℝ) ^ s) * C.eFunctionalStrict 1 (C.interToSum x) =
        ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ (C.interToSum x) ∧
      ENNReal.ofReal (sharpJacksonConst s τ) * C.approxScaleENorm s τ (C.interToSum x) =
        ENNReal.ofReal (‖C.interFst x‖ ^ s * ‖C.interSnd x‖) := by
  intro C; have hA := NormedSpace.IsQuasiNormedGroup.ofNormedAddCommGroup ℝ
  let f : Unit → ℝ := fun _ ↦ 1
  have hf0 : eLpZeroFun (Measure.dirac ()) f = 1 := by
    rw [eLpZeroFun_def, show {u : Unit | f u ≠ 0} = Set.univ from by ext; simp [f]]; simp
  have hfInf : eLpInfFun (Measure.dirac ()) f = 1 := by
    rw [eLpInfFun_def, show (fun u : Unit ↦ ENNReal.ofReal ‖f u‖) = fun _ ↦ (1 : ℝ≥0∞)
      from by ext; simp [f], essSup_const (1 : ℝ≥0∞) (NeZero.ne (Measure.dirac ()))]
  let x : C.InterType := lebesgueZeroInfInter (Measure.dirac ()) hA measurable_const
    (hf0 ▸ ENNReal.one_lt_top) (hfInf ▸ ENNReal.one_lt_top)
  have hfst : ‖C.interFst x‖ = 1 := by rw [lebesgueZeroInfInter_fst, L0Space.norm_def,
    L0Space.toAEMeasFun_ofMeasFun, eLpZero_mk, hf0, ENNReal.toReal_one]
  have hsnd : ‖C.interSnd x‖ = 1 := by rw [lebesgueZeroInfInter_snd, LInfSpace.norm_def,
    LInfSpace.toAEMeasFun_ofMeasFun, eLpInf_mk, hfInf, ENNReal.toReal_one]
  have hE : ∀ t : ℝ, 0 < t → C.eFunctionalStrict t (C.interToSum x) = if t ≤ 1 then 1 else 0 := by
    intro t ht; split_ifs with hle
    · refine le_antisymm ((C.eFunctionalStrict_le_of_decomp (a₀ := 0) (a₁ := C.interSnd x)
          (by simp [C.interToSum_eq_sndToSum]) (by simpa [C.quasi₀.norm_zero] using ht)).trans
          (by rw [hsnd, ENNReal.ofReal_one])) ?_
      rw [C.eFunctionalStrict_def]
      refine le_iInf fun a₀ ↦ le_iInf fun a₁ ↦ le_iInf fun hsum ↦ le_iInf fun ha₀ ↦ ?_
      have ha0_eq : a₀ = 0 := by
        have ha0_lt1 : ENNReal.ofReal ‖a₀‖ < 1 :=
          ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (ha₀.trans_le hle)
        rw [L0Space.ofReal_norm, eLpZero_rep, eLpZeroFun_def] at ha0_lt1
        have hnot : a₀.toAEMeasFun.rep () = 0 := by_contra fun hne ↦ by
          rw [Measure.dirac_apply' () (measurableSet_support_of_measurable hA
              continuous_norm.measurable a₀.toAEMeasFun.measurable_rep),
            Set.indicator_of_mem hne, Pi.one_apply] at ha0_lt1
          exact lt_irrefl 1 ha0_lt1
        exact L0Space.ext (by rw [← AEMeasFun.mk_rep a₀.toAEMeasFun, L0Space.toAEMeasFun_zero,
          ← AEMeasFun.mk_zero, AEMeasFun.mk_eq_mk_iff]; exact ae_of_all _ fun ⟨⟩ ↦ hnot)
      subst ha0_eq; rw [map_zero, zero_add, C.interToSum_eq_sndToSum] at hsum
      obtain rfl := C.sndToSum_injective hsum; rw [hsnd, ENNReal.ofReal_one]
    · push Not at hle; rw [← nonpos_iff_eq_zero]
      simpa [C.quasi₁.norm_zero] using C.eFunctionalStrict_le_of_decomp (a₀ := C.interFst x)
        (a₁ := 0) (by simp) (by rwa [hfst])
  have hnorm_val : C.approxScaleENorm s τ (C.interToSum x) =
      ENNReal.ofReal (sharpBernsteinConst s τ) := by
    refine le_antisymm ?_ ?_
    · have hle := C.approxScaleENorm_interToSum_le hs hτ x
      rwa [hfst, hsnd, Real.one_rpow, one_mul, ENNReal.ofReal_one, mul_one,
        ← sharpBernsteinConst_apply] at hle
    · rw [C.approxScaleENorm_eq_strict hs τ (C.interToSum x)]
      rcases eq_or_ne τ ∞ with rfl | hτtop
      · simp only [sharpBernsteinConst_apply, ↓reduceIte, ENNReal.ofReal_one, ENNReal.top_ne_zero]
        refine le_trans ?_ (le_iSup₂_of_le (1 : ℝ) one_pos le_rfl)
        rw [hE 1 one_pos, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, Real.one_rpow,
          ENNReal.ofReal_one, mul_one]
      · simp only [hτ, hτtop, ↓reduceIte]; set p := τ.toReal
        have hp := ENNReal.toReal_pos hτ hτtop; have hps := mul_pos hp hs
        have hr := ENNReal.rpow_le_rpow (by
          rw [← lintegral_Iic_one_rpow_multHaar hps, ← lintegral_indicator measurableSet_Iic]
          refine lintegral_mono_ae ?_; filter_upwards [TauCeti.ae_pos_multHaar] with t ht
          by_cases ht1 : t ≤ 1
          · rw [indicator_of_mem (mem_Iic.mpr ht1), hE t ht, ite_eq_left_iff.mpr fun h ↦ absurd
              ht1 h, mul_one, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht s),
              ← Real.rpow_mul ht.le, mul_comm s p]
          · rw [indicator_of_notMem (by simpa using ht1), hE t ht,
              ite_eq_right_iff.mpr fun h ↦ absurd h ht1, mul_zero, ENNReal.zero_rpow_of_pos hp]
            : ENNReal.ofReal (p * s)⁻¹ ≤ ∫⁻ t, (ENNReal.ofReal (t ^ s) *
              C.eFunctionalStrict t (C.interToSum x)) ^ p ∂TauCeti.multHaar)
          (one_div_pos.mpr hp).le
        rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hps), one_div, Real.inv_rpow hps.le,
          ← Real.rpow_neg hps.le] at hr
        simpa only [sharpBernsteinConst_apply, hτtop, ↓reduceIte, one_div] using hr
  refine ⟨x, hfst, hsnd, hE, hnorm_val, ?_, ?_⟩
  · rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, hE 1 one_pos,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hnorm_val,
      ← ENNReal.ofReal_mul (sharpJacksonConst_pos hs hτ).le,
      sharpJacksonConst_mul_sharpBernsteinConst hs hτ, ENNReal.ofReal_one]
  · rw [hnorm_val, ← ENNReal.ofReal_mul (sharpJacksonConst_pos hs hτ).le,
      sharpJacksonConst_mul_sharpBernsteinConst hs hτ, hfst, hsnd, Real.one_rpow, mul_one]

end Theorem21

/-! ### 4. Corollaries 2.0, 2.4, 2.2, 2.3, and primary monotonicity (`L386–457`) -/

section Corollaries
variable {A₀ A₁ V : Type*} [AddCommGroup A₀] [Norm A₀] [AddCommGroup A₁] [Norm A₁]
  [AddCommGroup V] (C : GroupCouple A₀ A₁ V)

/-- Corollary `\ref{c2.0}` (`L386–398`): sequential quasi-completeness. -/
theorem approxScaleSpaceThetaQ_and_kTwo_isQuasiComplete (hsep : C.IsSeparated) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) (hc₀ : NormedSpace.IsQuasiComplete A₀)
    (hc₁ : NormedSpace.IsQuasiComplete A₁) :
    NormedSpace.IsQuasiComplete (ApproxScaleSpaceThetaQ C θ q) ∧
      NormedSpace.IsQuasiComplete (C.KTwoSpace θ q) :=
  ⟨GroupCouple.ApproxScaleSpace.isQuasiComplete C hsep (sOfTheta_pos hθ0 hθ1)
      (tauOfThetaQ_ne_zero hθ0 hq) hc₀ hc₁,
    GroupCouple.KTwoSpace.isQuasiComplete C hsep hθ0 hθ1 hq hc₀ hc₁⟩

section OperatorMap
variable {B₀ B₁ W : Type*} [AddCommGroup B₀] [Norm B₀] [AddCommGroup B₁] [Norm B₁]
  [AddCommGroup W] {D : GroupCouple B₀ B₁ W}

/-- Corollary `\ref{2.4}` (`L400–417`): additive map induced by intertwining `(T₀, T₁)`. -/
def approxScaleMap (T : C.SumType →+ D.SumType) {T₀ : A₀ → B₀} {T₁ : A₁ → B₁}
    (hT₀ : ∀ a₀, T (C.fstToSum a₀) = D.fstToSum (T₀ a₀))
    (hT₁ : ∀ a₁, T (C.sndToSum a₁) = D.sndToSum (T₁ a₁)) {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ₁ : 0 < κ₁) (h₀ : ∀ a₀, ‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖) (h₁ : ∀ a₁, ‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖)
    (s : ℝ) (τ : ℝ≥0∞) : C.ApproxScaleSpace s τ →+ D.ApproxScaleSpace s τ where
  toFun x := ⟨T x.toSum, D.mem_approxScaleSubgroup_iff.mpr
    ((GroupCouple.approxScaleENorm_map_le T hT₀ hT₁ hκ₀ hκ₁ h₀ h₁ s τ x.toSum).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (C.mem_approxScaleSubgroup_iff.mp x.mem)))⟩
  map_zero' := GroupCouple.ApproxScaleSpace.ext (map_zero T)
  map_add' x y := GroupCouple.ApproxScaleSpace.ext (map_add T x.toSum y.toSum)
@[simp] theorem toSum_approxScaleMap (T : C.SumType →+ D.SumType) {T₀ : A₀ → B₀} {T₁ : A₁ → B₁}
    (hT₀ : ∀ a₀, T (C.fstToSum a₀) = D.fstToSum (T₀ a₀))
    (hT₁ : ∀ a₁, T (C.sndToSum a₁) = D.sndToSum (T₁ a₁)) {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ₁ : 0 < κ₁) (h₀ : ∀ a₀, ‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖) (h₁ : ∀ a₁, ‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖)
    (s : ℝ) (τ : ℝ≥0∞) (x : C.ApproxScaleSpace s τ) :
    (approxScaleMap C T hT₀ hT₁ hκ₀ hκ₁ h₀ h₁ s τ x).toSum = T x.toSum := by rfl

/-- Sharp operator norm bound `‖approxScaleMap x‖ ≤ κ₀ ^ s * κ₁ * ‖x‖` (`\ref{2.4}`). -/
theorem norm_approxScaleMap_le (T : C.SumType →+ D.SumType) {T₀ : A₀ → B₀} {T₁ : A₁ → B₁}
    (hT₀ : ∀ a₀, T (C.fstToSum a₀) = D.fstToSum (T₀ a₀))
    (hT₁ : ∀ a₁, T (C.sndToSum a₁) = D.sndToSum (T₁ a₁)) {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ₁ : 0 < κ₁) (h₀ : ∀ a₀, ‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖) (h₁ : ∀ a₁, ‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖)
    (s : ℝ) (τ : ℝ≥0∞) (x : C.ApproxScaleSpace s τ) :
    ‖approxScaleMap C T hT₀ hT₁ hκ₀ hκ₁ h₀ h₁ s τ x‖ ≤ κ₀ ^ s * κ₁ * ‖x‖ := by
  have hκnn := mul_nonneg (Real.rpow_nonneg hκ₀.le s) hκ₁.le
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκnn ((GroupCouple.ApproxScaleSpace.norm_def x) ▸
      ENNReal.toReal_nonneg)), ENNReal.ofReal_mul hκnn, GroupCouple.ApproxScaleSpace.ofReal_norm,
    GroupCouple.ApproxScaleSpace.ofReal_norm, toSum_approxScaleMap]
  exact GroupCouple.approxScaleENorm_map_le T hT₀ hT₁ hκ₀ hκ₁ h₀ h₁ s τ x.toSum

/-- Elementary analytic inequality `1 ≤ 4 ^ θ⁻¹ * (θ * q.toReal ^ 2) ^ (-(θ * q.toReal)⁻¹)`. -/
theorem one_le_printedOperatorFactor {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞}
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) :
    1 ≤ 4 ^ θ⁻¹ * (θ * q.toReal ^ 2) ^ (-(θ * q.toReal)⁻¹) := by
  set p := q.toReal; have hp : 0 < p := ENNReal.toReal_pos hq0 hqtop
  have hlog_p : Real.log p < p / 2 := (Real.log_lt_iff_lt_exp hp).mpr (by
    linarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ p / 2), sq_nonneg (p - 2)])
  have hlog4 : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr (Real.exp_one_lt_d9.trans (by norm_num))
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  refine ((Real.log_pos_iff (by positivity)).mp ?_).le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
    Real.log_rpow (by positivity), Real.log_mul hθ0.ne' (pow_pos hp 2).ne', Real.log_pow,
    show θ⁻¹ * Real.log 4 + -(θ * p)⁻¹ * (Real.log θ + ↑(2 : ℕ) * Real.log p) =
      θ⁻¹ * (Real.log 4 - (Real.log θ + 2 * Real.log p) / p) by
        push_cast; field_simp [hθ0.ne', hp.ne']; ring]
  have h1 : (Real.log θ + 2 * Real.log p) / p < 1 := (div_lt_one hp).mpr (by linarith)
  exact mul_pos (inv_pos.mpr hθ0) (sub_pos.mpr (by linarith))

/-- Printed operator norm bound in Corollary `\ref{2.4}` (`L416`). -/
theorem norm_approxScaleMap_theta_q_le_printed (T : C.SumType →+ D.SumType) {T₀ : A₀ → B₀}
    {T₁ : A₁ → B₁} (hT₀ : ∀ a₀, T (C.fstToSum a₀) = D.fstToSum (T₀ a₀))
    (hT₁ : ∀ a₁, T (C.sndToSum a₁) = D.sndToSum (T₁ a₁)) {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀)
    (hκ₁ : 0 < κ₁) (h₀ : ∀ a₀, ‖T₀ a₀‖ ≤ κ₀ * ‖a₀‖) (h₁ : ∀ a₁, ‖T₁ a₁‖ ≤ κ₁ * ‖a₁‖)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (x : ApproxScaleSpaceThetaQ C θ q) :
    ‖approxScaleMap C T hT₀ hT₁ hκ₀ hκ₁ h₀ h₁ (sOfTheta θ) (tauOfThetaQ θ q) x‖ ≤
      4 ^ θ⁻¹ * (θ * q.toReal ^ 2) ^ (-(θ * q.toReal)⁻¹) * κ₀ ^ sOfTheta θ * κ₁ * ‖x‖ :=
  ((norm_approxScaleMap_le C T hT₀ hT₁ hκ₀ hκ₁ h₀ h₁ (sOfTheta θ) (tauOfThetaQ θ q) x).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
        (mul_nonneg (Real.rpow_nonneg hκ₀.le (sOfTheta θ)) hκ₁.le)
        (one_le_printedOperatorFactor hθ0 hθ1 hq0 hqtop))
      ((GroupCouple.ApproxScaleSpace.norm_def x) ▸ ENNReal.toReal_nonneg))).trans_eq (by ring)

end OperatorMap

/-- Corollary `\ref{c2.2}` (`L419–436`): group reiteration in `(sOfTheta, tauOfThetaQ)` with
subgroup coincidence and explicit `KTwoSpace` and `ApproxScaleSpaceThetaQ` quasinorm equivalence. -/
theorem reiteration_theta_q {A'₀ A'₁ W : Type*} [AddCommGroup A'₀] [Norm A'₀]
    [AddCommGroup A'₁] [Norm A'₁] [AddCommGroup W] {D : GroupCouple A'₀ A'₁ W}
    (j : D.SumType →+ C.SumType) (hj : Function.Injective j) {θ₀ θ₁ η : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1) (hη₀ : 0 < η) (hη₁ : η < 1) {q : ℝ≥0∞} (hq : q ≠ 0)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsub₀ : ∀ a'₀ : A'₀,
      C.kTwoMethodENorm θ₀ ∞ (j (D.fstToSum a'₀)) ≤ ENNReal.ofReal M₀ * ENNReal.ofReal ‖a'₀‖)
    (hsub₁ : ∀ a'₁ : A'₁,
      C.kTwoMethodENorm θ₁ ∞ (j (D.sndToSum a'₁)) ≤ ENNReal.ofReal M₁ * ENNReal.ofReal ‖a'₁‖)
    {m₀ m₁ : ℝ} (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hlift₀ : ∀ u : C.SumType, C.kTwoMethodENorm θ₀ q u < ∞ →
      ∃ a'₀ : A'₀, j (D.fstToSum a'₀) = u ∧
        ENNReal.ofReal ‖a'₀‖ ≤ ENNReal.ofReal m₀ * C.kTwoMethodENorm θ₀ q u)
    (hlift₁ : ∀ u : C.SumType, C.kTwoMethodENorm θ₁ q u < ∞ →
      ∃ a'₁ : A'₁, j (D.sndToSum a'₁) = u ∧
        ENNReal.ofReal ‖a'₁‖ ≤ ENNReal.ofReal m₁ * C.kTwoMethodENorm θ₁ q u) :
    let θ := (1 - η) * θ₀ + η * θ₁
    (D.approxScaleSubgroup (sOfTheta η) (tauOfThetaQ η q)).map j =
        C.approxScaleSubgroup (sOfTheta θ) (tauOfThetaQ θ q) ∧
      (D.kTwoSubgroup η q).map j = C.kTwoSubgroup θ q ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        (∀ v : D.SumType,
          C.kTwoMethodENorm θ q (j v) ≤ ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v) ∧
        (∀ v : D.SumType,
          D.kTwoMethodENorm η q v ≤ ENNReal.ofReal c₂ * C.kTwoMethodENorm θ q (j v)) ∧
        (∀ (x : D.KTwoSpace η q) (y : C.KTwoSpace θ q),
          y.toSum = j x.toSum → ‖y‖ ≤ c₁ * ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖y‖)) ∧
      (∃ k₁ k₂ : ℝ, 0 < k₁ ∧ 0 < k₂ ∧
        (∀ v : D.SumType,
          C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ ≤
            ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η) ∧
        (∀ v : D.SumType,
          D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η ≤
            ENNReal.ofReal k₂ * C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ) ∧
        (∀ (x : ApproxScaleSpaceThetaQ D η q) (y : ApproxScaleSpaceThetaQ C θ q),
          y.toSum = j x.toSum → ‖y‖ ^ θ ≤ k₁ * ‖x‖ ^ η ∧ ‖x‖ ^ η ≤ k₂ * ‖y‖ ^ θ)) := by
  intro θ
  have hθ0 : 0 < θ := by dsimp only [θ]; nlinarith
  have hθ1 : θ < 1 := by dsimp only [θ]; nlinarith
  have hsub : (D.approxScaleSubgroup (sOfTheta η) (tauOfThetaQ η q)).map j =
      C.approxScaleSubgroup (sOfTheta θ) (tauOfThetaQ θ q) := by
    simp only [sOfTheta_apply, tauOfThetaQ_apply]
    exact GroupCouple.approxScaleSubgroup_reiterate j hj hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hM₀ hM₁
      hsub₀ hsub₁ hm₀ hm₁ hlift₀ hlift₁
  have hk2sub : (D.kTwoSubgroup η q).map j = C.kTwoSubgroup θ q :=
    GroupCouple.kTwoSubgroup_reiterate j hj hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hM₀ hM₁ hsub₀ hsub₁
      hm₀ hm₁ hlift₀ hlift₁
  obtain ⟨a₁, ha₁_pos, ha₁⟩ := GroupCouple.kInfMethodENorm_reiterate_le j hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq
    hM₀ hM₁ hsub₀ hsub₁
  obtain ⟨a₂, ha₂_pos, ha₂⟩ := GroupCouple.exists_mem_sumType_kInfMethodENorm_le_reiterate j hj
    hθ₀ hθ₀₁ hθ₁ hη₀ hη₁ hq hm₀ hm₁ hlift₀ hlift₁
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  set c₁ : ℝ := Real.sqrt 2 * a₁
  set c₂ : ℝ := Real.sqrt 2 * a₂
  have hc₁_pos : 0 < c₁ := mul_pos hsqrt2 ha₁_pos
  have hc₂_pos : 0 < c₂ := mul_pos hsqrt2 ha₂_pos
  have hc₁_enorm : ∀ v : D.SumType,
      C.kTwoMethodENorm θ q (j v) ≤ ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v := fun v ↦ by
    calc C.kTwoMethodENorm θ q (j v)
        ≤ ENNReal.ofReal (Real.sqrt 2) * C.kInfMethodENorm θ q (j v) :=
          (kInf_equiv_kTwo C 1 θ q (j v)).2.2
      _ ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal a₁ * D.kInfMethodENorm η q v) :=
          mul_le_mul_of_nonneg_left (ha₁ v) zero_le
      _ = ENNReal.ofReal c₁ * D.kInfMethodENorm η q v := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hsqrt2.le]
      _ ≤ ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v :=
          mul_le_mul_of_nonneg_left (kInf_equiv_kTwo D 1 η q v).2.1 zero_le
  have hc₂_enorm : ∀ v : D.SumType,
      D.kTwoMethodENorm η q v ≤ ENNReal.ofReal c₂ * C.kTwoMethodENorm θ q (j v) := fun v ↦ by
    rcases eq_top_or_lt_top (C.kTwoMethodENorm θ q (j v)) with htop | hfin
    · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₂_pos).ne']
      exact le_top
    · have hfinI : C.kInfMethodENorm θ q (j v) < ∞ :=
        (kInf_equiv_kTwo C 1 θ q (j v)).2.1.trans_lt hfin
      obtain ⟨w, hw_eq, hw_bd⟩ := ha₂ (j v) hfinI
      have hwv : w = v := hj hw_eq
      rw [hwv] at hw_bd
      calc D.kTwoMethodENorm η q v
          ≤ ENNReal.ofReal (Real.sqrt 2) * D.kInfMethodENorm η q v :=
            (kInf_equiv_kTwo D 1 η q v).2.2
        _ ≤ ENNReal.ofReal (Real.sqrt 2) * (ENNReal.ofReal a₂ * C.kInfMethodENorm θ q (j v)) :=
            mul_le_mul_of_nonneg_left hw_bd zero_le
        _ = ENNReal.ofReal c₂ * C.kInfMethodENorm θ q (j v) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hsqrt2.le]
        _ ≤ ENNReal.ofReal c₂ * C.kTwoMethodENorm θ q (j v) :=
            mul_le_mul_of_nonneg_left (kInf_equiv_kTwo C 1 θ q (j v)).2.1 zero_le
  have hk2_norm : ∀ (x : D.KTwoSpace η q) (y : C.KTwoSpace θ q),
      y.toSum = j x.toSum → ‖y‖ ≤ c₁ * ‖x‖ ∧ ‖x‖ ≤ c₂ * ‖y‖ := by
    intro x y hy
    have hx_nn : 0 ≤ ‖x‖ := (GroupCouple.KTwoSpace.norm_def x) ▸ ENNReal.toReal_nonneg
    have hy_nn : 0 ≤ ‖y‖ := (GroupCouple.KTwoSpace.norm_def y) ▸ ENNReal.toReal_nonneg
    refine ⟨(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₁_pos.le hx_nn)).mp ?_,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc₂_pos.le hy_nn)).mp ?_⟩
    · rw [ENNReal.ofReal_mul hc₁_pos.le, GroupCouple.KTwoSpace.ofReal_norm,
        GroupCouple.KTwoSpace.ofReal_norm, hy]
      exact hc₁_enorm x.toSum
    · rw [ENNReal.ofReal_mul hc₂_pos.le, GroupCouple.KTwoSpace.ofReal_norm,
        GroupCouple.KTwoSpace.ofReal_norm, hy]
      exact hc₂_enorm x.toSum
  let αC : ℝ := if q = ∞ then (1 : ℝ) else θ ^ q.toReal⁻¹
  let βC : ℝ := Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else θ ^ (-q.toReal⁻¹))
  let αD : ℝ := if q = ∞ then (1 : ℝ) else η ^ q.toReal⁻¹
  let βD : ℝ := Real.sqrt 2 * (if q = ∞ then (1 : ℝ) else η ^ (-q.toReal⁻¹))
  have hαC_pos : 0 < αC := by
    dsimp only [αC]; split_ifs; · exact one_pos
    exact Real.rpow_pos_of_pos hθ0 _
  have hβC_pos : 0 < βC := by
    dsimp only [βC]; refine mul_pos hsqrt2 ?_; split_ifs; · exact one_pos
    exact Real.rpow_pos_of_pos hθ0 _
  have hαD_pos : 0 < αD := by
    dsimp only [αD]; split_ifs; · exact one_pos
    exact Real.rpow_pos_of_pos hη₀ _
  have hβD_pos : 0 < βD := by
    dsimp only [βD]; refine mul_pos hsqrt2 ?_; split_ifs; · exact one_pos
    exact Real.rpow_pos_of_pos hη₀ _
  set k₁ : ℝ := αC * c₁ * βD
  set k₂ : ℝ := αD * c₂ * βC
  have hk₁_pos : 0 < k₁ := mul_pos (mul_pos hαC_pos hc₁_pos) hβD_pos
  have hk₂_pos : 0 < k₂ := mul_pos (mul_pos hαD_pos hc₂_pos) hβC_pos
  have hk₁_enorm : ∀ v : D.SumType,
      C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ ≤
        ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η := fun v ↦ by
    calc C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ
        ≤ ENNReal.ofReal αC * C.kTwoMethodENorm θ q (j v) :=
          approxScaleENorm_rpow_le_kTwoMethodENorm_theta_q C hθ0 hθ1 hq (j v)
      _ ≤ ENNReal.ofReal αC * (ENNReal.ofReal c₁ * D.kTwoMethodENorm η q v) :=
          mul_le_mul_of_nonneg_left (hc₁_enorm v) zero_le
      _ ≤ ENNReal.ofReal αC * (ENNReal.ofReal c₁ *
            (ENNReal.ofReal βD * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (kTwoMethodENorm_rpow_le_approxScaleENorm_theta_q D hη₀ hη₁ hq v) zero_le)
            zero_le
      _ = ENNReal.ofReal k₁ * D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hαC_pos.le,
            ← ENNReal.ofReal_mul (mul_pos hαC_pos hc₁_pos).le]
  have hk₂_enorm : ∀ v : D.SumType,
      D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η ≤
        ENNReal.ofReal k₂ * C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ :=
          fun v ↦ by
    calc D.approxScaleENorm (sOfTheta η) (tauOfThetaQ η q) v ^ η
        ≤ ENNReal.ofReal αD * D.kTwoMethodENorm η q v :=
          approxScaleENorm_rpow_le_kTwoMethodENorm_theta_q D hη₀ hη₁ hq v
      _ ≤ ENNReal.ofReal αD * (ENNReal.ofReal c₂ * C.kTwoMethodENorm θ q (j v)) :=
          mul_le_mul_of_nonneg_left (hc₂_enorm v) zero_le
      _ ≤ ENNReal.ofReal αD * (ENNReal.ofReal c₂ *
            (ENNReal.ofReal βC *
              C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (kTwoMethodENorm_rpow_le_approxScaleENorm_theta_q C hθ0 hθ1 hq (j v)) zero_le)
            zero_le
      _ = ENNReal.ofReal k₂ * C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) (j v) ^ θ := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hαD_pos.le,
            ← ENNReal.ofReal_mul (mul_pos hαD_pos hc₂_pos).le]
  have has_norm : ∀ (x : ApproxScaleSpaceThetaQ D η q) (y : ApproxScaleSpaceThetaQ C θ q),
      y.toSum = j x.toSum → ‖y‖ ^ θ ≤ k₁ * ‖x‖ ^ η ∧ ‖x‖ ^ η ≤ k₂ * ‖y‖ ^ θ := by
    intro x y hy
    have hx_nn : 0 ≤ ‖x‖ := (GroupCouple.ApproxScaleSpace.norm_def x) ▸ ENNReal.toReal_nonneg
    have hy_nn : 0 ≤ ‖y‖ := (GroupCouple.ApproxScaleSpace.norm_def y) ▸ ENNReal.toReal_nonneg
    refine ⟨(ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hk₁_pos.le (Real.rpow_nonneg hx_nn η))).mp ?_,
        (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hk₂_pos.le (Real.rpow_nonneg hy_nn θ))).mp ?_⟩
    · rw [ENNReal.ofReal_mul hk₁_pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg hy_nn hθ0.le,
        ← ENNReal.ofReal_rpow_of_nonneg hx_nn hη₀.le,
        GroupCouple.ApproxScaleSpace.ofReal_norm, GroupCouple.ApproxScaleSpace.ofReal_norm, hy]
      exact hk₁_enorm x.toSum
    · rw [ENNReal.ofReal_mul hk₂_pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg hx_nn hη₀.le,
        ← ENNReal.ofReal_rpow_of_nonneg hy_nn hθ0.le,
        GroupCouple.ApproxScaleSpace.ofReal_norm, GroupCouple.ApproxScaleSpace.ofReal_norm, hy]
      exact hk₂_enorm x.toSum
  exact ⟨hsub, hk2sub, ⟨c₁, c₂, hc₁_pos, hc₂_pos, hc₁_enorm, hc₂_enorm, hk2_norm⟩,
    ⟨k₁, k₂, hk₁_pos, hk₂_pos, hk₁_enorm, hk₂_enorm, has_norm⟩⟩

private lemma tauOfThetaQ_mono {θ : ℝ} (hθ0 : 0 ≤ θ) {q p : ℝ≥0∞} (hqp : q ≤ p) :
    tauOfThetaQ θ q ≤ tauOfThetaQ θ p := by
  rw [tauOfThetaQ_apply, tauOfThetaQ_apply]; rcases eq_or_ne p ∞ with rfl | hptop; · simp
  have hqtop : q ≠ ∞ := (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hptop)).ne
  simp only [hqtop, hptop, ↓reduceIte]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hptop hqp) hθ0)

/-- Corollary `\ref{c2.3}` (`L438–448`): secondary exponent monotonicity for `0 < q ≤ p ≤ ∞`. -/
theorem approxScaleSubgroup_mono_secondary_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q p : ℝ≥0∞} (hq : q ≠ 0) (hqp : q ≤ p) :
    C.approxScaleSubgroup (sOfTheta θ) (tauOfThetaQ θ q) ≤
      C.approxScaleSubgroup (sOfTheta θ) (tauOfThetaQ θ p) :=
  C.approxScaleSubgroup_mono_secondary (sOfTheta_pos hθ0 hθ1)
    (tauOfThetaQ_ne_zero hθ0 hq) (tauOfThetaQ_mono hθ0.le hqp)

/-- Quantitative secondary exponent monotonicity on `approxScaleENorm` for `0 < q ≤ p ≤ ∞`. -/
theorem approxScaleENorm_le_of_exponent_le_theta_q {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q p : ℝ≥0∞} (hq : q ≠ 0) (hqp : q ≤ p) (u : C.SumType) :
    C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ p) u ≤
      ENNReal.ofReal (if tauOfThetaQ θ q = ∞ then 1
        else if tauOfThetaQ θ p = ∞ then
          ((tauOfThetaQ θ q).toReal * sOfTheta θ) ^ (tauOfThetaQ θ q).toReal⁻¹
        else ((tauOfThetaQ θ q).toReal * sOfTheta θ) ^
          ((tauOfThetaQ θ q).toReal⁻¹ - (tauOfThetaQ θ p).toReal⁻¹)) *
        C.approxScaleENorm (sOfTheta θ) (tauOfThetaQ θ q) u :=
  C.approxScaleENorm_le_of_exponent_le (sOfTheta_pos hθ0 hθ1)
    (tauOfThetaQ_ne_zero hθ0 hq) (tauOfThetaQ_mono hθ0.le hqp) u

/-- Unlabelled Corollary (`L450–457`): primary monotonicity under `ι : A₁ →+ A₀`. -/
theorem approxScaleSubgroup_mono_primary_theta_q (ι : A₁ →+ A₀)
    (hι_compat : ∀ a₁, C.embed₀ (ι a₁) = C.embed₁ a₁) {M : ℝ} (hM : 0 ≤ M)
    (hι_bd : ∀ a₁, ‖ι a₁‖ ≤ M * ‖a₁‖) {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) :
    C.approxScaleSubgroup (sOfTheta θ₁) (tauOfThetaQ θ₁ q) ≤
      C.approxScaleSubgroup (sOfTheta θ₀) (tauOfThetaQ θ₀ q) := by
  simp only [sOfTheta_apply, tauOfThetaQ_apply]
  exact C.approxScaleSubgroup_mono_primary ι hι_compat hM hι_bd hθ₀ hθ₀₁ hθ₁ hq

/-- Quantitative primary parameter monotonicity on `kInfMethodENorm` under `ι : A₁ →+ A₀`. -/
theorem kInfMethodENorm_mono_of_embed_theta_q (ι : A₁ →+ A₀)
    (hι_compat : ∀ a₁, C.embed₀ (ι a₁) = C.embed₁ a₁) {M : ℝ} (hM : 0 ≤ M)
    (hι_bd : ∀ a₁, ‖ι a₁‖ ≤ M * ‖a₁‖) {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {q : ℝ≥0∞} (hq : q ≠ 0) (u : C.SumType) :
    C.kInfMethodENorm θ₀ q u ≤ ENNReal.ofReal (if q = ∞ then C.K₀ * (1 + M)
        else (1 + (C.K₀ * (1 + M)) ^ q.toReal * (θ₁ / θ₀)) ^ q.toReal⁻¹) *
      C.kInfMethodENorm θ₁ q u :=
  C.kInfMethodENorm_mono_of_embed ι hι_compat hM hι_bd hθ₀ hθ₀₁ hθ₁ hq u

end Corollaries

/-! ### 5. Section 3 equimeasurability & layer-cake wrappers (`L486, L504`) -/

section EquimeasurabilityAndLayerCake
variable {X A : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Equimeasurability (`L486`): `m(σ, f) = m(σ, f*)` for `A`-valued functions. -/
theorem eMeasure_rearrangement_eq [Norm A] (f : X → A) (σ : ℝ≥0∞) :
    μ {x : X | σ < ENNReal.ofReal ‖f x‖} = volume.restrict (Ioi (0 : ℝ))
      {t : ℝ | σ < μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t} :=
  (μ.volume_restrict_setOf_lt_decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) σ).symm

/-- Layer-cake and decreasing-rearrangement `L^p` identities (`L504`) for `0 < p`. -/
theorem lintegral_rpow_eq_layerCake_and_rearrangement [AddCommGroup A] [Norm A] {K : ℝ}
    (hA : NormedSpace.IsQuasiNormedGroup A K) [MeasurableSpace A]
    (hnorm : Measurable (norm : A → ℝ)) {f : X → A} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = ENNReal.ofReal p * ∫⁻ σ in Ioi (0 : ℝ),
        ENNReal.ofReal (σ ^ (p - 1)) * μ {x : X | ENNReal.ofReal σ < ENNReal.ofReal ‖f x‖} ∧
      ENNReal.ofReal p * ∫⁻ σ in Ioi (0 : ℝ),
          ENNReal.ofReal (σ ^ (p - 1)) * μ {x : X | ENNReal.ofReal σ < ENNReal.ofReal ‖f x‖} =
        ∫⁻ t in Ioi (0 : ℝ),
          (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal ‖f x‖) t) ^ p := by
  have h_first : ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = ENNReal.ofReal p * ∫⁻ σ in Ioi (0 : ℝ),
      ENNReal.ofReal (σ ^ (p - 1)) * μ {x : X | ENNReal.ofReal σ < ENNReal.ofReal ‖f x‖} := by
    rw [lintegral_congr_ae (ae_of_all μ fun x ↦ ENNReal.ofReal_rpow_of_nonneg (hA.norm_nonneg _)
        hp.le), MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ := μ)
        (ae_of_all μ fun x ↦ hA.norm_nonneg (f x)) (hnorm.comp hf).aemeasurable hp]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun σ (hσ : 0 < σ) ↦ ?_
    rw [mul_comm]; congr 2; ext x; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hσ.le).symm
  exact ⟨h_first, h_first.symm.trans (μ.lintegral_rpow_decreasingRearrangement
    (ENNReal.measurable_ofReal.comp (hnorm.comp hf)).aemeasurable hp).symm⟩

end EquimeasurabilityAndLayerCake

end Papers.arxiv_2405_09775
