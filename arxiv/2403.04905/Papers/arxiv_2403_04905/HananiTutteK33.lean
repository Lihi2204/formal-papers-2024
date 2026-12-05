module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Elementary Strong Hanani–Tutte Theorem for $K_{3,3}$ and Planar Region Obstruction

Proves the strong Hanani–Tutte obstruction for $K_{3,3}$ directly via continuous real angle lifts
on `I = unitInterval` and `[0, 1]²` homotopy invariance (van Kampen's mod-2 obstruction), without
requiring Schoenflies or general homology theory:

1. Every continuous nowhere-zero path `α : I → ℂ` admits a continuous real angle lift
   `θ : I → ℝ` with `α t = ‖α t‖ * exp (2 * π * I * θ t)`, unique up to an integer constant,
   defining the additive angle increment `angleIncrement α hα = θ 1 - θ 0`.
2. For any continuous nowhere-zero map `D : I × I → ℂ`, the boundary sum of angle increments
   around `∂(I × I)` vanishes identically.
3. No six points `p, q : Fin 3 → ℂ` and nine continuous paths `γ i j : Path (p i) (q j)` can
   have pairwise disjoint ranges across all vertex-disjoint edge pairs (`i₁ ≠ i₂ ∧ j₁ ≠ j₂`).
4. Consequently, in any finite topologically planar graph `G₀`, any nine connected subgraphs
   `Q i j ⊆ V₀` connecting nonempty subgraphs `R_a i` to `R_b j` must admit a pair of
   vertex-disjoint edges `(i₁, j₁)` and `(i₂, j₂)` with `(Q i₁ j₁ ∩ Q i₂ j₂).Nonempty`.

## Main results

- `not_exists_disjoint_edge_curves_k33`: strong Hanani–Tutte theorem for $K_{3,3}$ in `ℂ`.
- `exists_disjoint_crossing_k33_of_planar`: planar host-graph $K_{3,3}$ disjoint-crossing
  obstruction for connected subgraphs `Q i j`.

## References

- E. R. van Kampen, *Komplexe in euklidischen Räumen*, Abh. Math. Sem. Univ. Hamburg 9 (1932),
  72–78.
- W. T. Tutte, *Toward a theory of crossing numbers*, J. Combin. Theory 8 (1970), 45–53.
-/

public section

namespace Papers.arxiv_2403_04905

open Complex Set Topology Filter SimpleGraph
open scoped unitInterval BigOperators

/-! ### 1. Continuous Angle Lifts on `I` and `I × I` -/

section AngleLift

private noncomputable def unitExp (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

private lemma unitExp_add (a b : ℝ) : unitExp (a + b) = unitExp a * unitExp b := by
  unfold unitExp
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private lemma unitExp_half : unitExp (1 / 2 : ℝ) = -1 := by
  unfold unitExp
  have h : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private lemma unitExp_eq_iff (a b : ℝ) : unitExp a = unitExp b ↔ ∃ n : ℤ, a - b = n := by
  unfold unitExp
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : ((2 * Real.pi * a : ℝ) : ℂ) =
        ((2 * Real.pi * b + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hI
      push_cast at hn ⊢; linear_combination hn
    have h2 : 2 * Real.pi * a = 2 * Real.pi * b + (n : ℝ) * (2 * Real.pi) :=
      Complex.ofReal_injective h1
    nlinarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : 2 * Real.pi * a = 2 * Real.pi * b + (n : ℝ) * (2 * Real.pi) := by
      rw [show a = b + (n : ℝ) by linarith]; ring
    have h2 : ((2 * Real.pi * a : ℝ) : ℂ) =
        ((2 * Real.pi * b + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
      congrArg Complex.ofReal h1
    push_cast at h2 ⊢
    linear_combination h2 * Complex.I

private lemma norm_mul_unitExp_arg (z : ℂ) :
    (‖z‖ : ℂ) * unitExp (z.arg / (2 * Real.pi)) = z := by
  unfold unitExp
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hpi]
  exact Complex.norm_mul_exp_arg_mul_I z

private lemma unitExp_arg_eq_div_norm {z : ℂ} (hz : z ≠ 0) :
    unitExp (z.arg / (2 * Real.pi)) = z / (‖z‖ : ℂ) := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [eq_div_iff hn, mul_comm]
  exact norm_mul_unitExp_arg z

private lemma re_pos_of_norm_div_sub_one_lt {z w : ℂ} (hw : w ≠ 0) (hlt : ‖z - w‖ < ‖w‖) :
    0 < (z / w).re := by
  have hnorm : ‖z / w - 1‖ < 1 := by
    rw [show z / w - 1 = (z - w) / w by field_simp [hw], norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hw)).mpr hlt
  have hre : |(z / w - 1).re| ≤ ‖z / w - 1‖ := Complex.abs_re_le_norm _
  have h1 : (z / w - 1).re = (z / w).re - 1 := by simp
  have hlt' : |(z / w).re - 1| < 1 := by rw [← h1]; exact hre.trans_lt hnorm
  rw [abs_lt] at hlt'
  linarith

private lemma abs_arg_div_two_pi_lt_quarter {z : ℂ} (hre : 0 < z.re) :
    |z.arg / (2 * Real.pi)| < 1 / 4 := by
  have hcos : 0 < Real.cos z.arg := by
    have hne : z ≠ 0 := fun h0 ↦ by simp [h0] at hre
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hne
    rw [Complex.cos_arg hne]
    exact div_pos hre hn
  have hmem : z.arg ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hlt1 : -(Real.pi / 2) < z.arg := by
    by_contra hle; push Not at hle
    have hneg : Real.cos z.arg ≤ 0 := by
      have : Real.cos z.arg = Real.cos (-z.arg) := (Real.cos_neg _).symm
      rw [this]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith)
        (by linarith [hmem.1, Real.pi_pos])
    linarith
  have hlt2 : z.arg < Real.pi / 2 := by
    by_contra hle; push Not at hle
    have hneg : Real.cos z.arg ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hmem.2, Real.pi_pos])
    linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [abs_div, abs_of_pos hpi, div_lt_iff₀ hpi, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- A continuous real function on a connected subset of `ℝ` taking only integer values is
constant. -/
private lemma eq_of_continuous_int_valued {s : Set ℝ} (hs : IsPreconnected s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) (hint : ∀ x ∈ s, ∃ n : ℤ, g x = n)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : g a = g b := by
  by_contra hne
  have hcontra : ∀ x y : ℝ, x ∈ s → y ∈ s → g x < g y → False := by
    intro x y hx hy hlt
    obtain ⟨nx, hnx⟩ := hint x hx
    obtain ⟨ny, hny⟩ := hint y hy
    have hlt_int : nx < ny := by
      have : (nx : ℝ) < (ny : ℝ) := by linarith
      exact_mod_cast this
    have hmid : (nx : ℝ) + 1 / 2 ∈ Icc (g x) (g y) := by
      have : (nx : ℝ) + 1 ≤ (ny : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hlt_int)
      exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, hgc⟩ := hs.intermediate_value hx hy hg hmid
    obtain ⟨nc, hnc⟩ := hint c hc
    have h2 : (2 * nx + 1 : ℤ) = (2 * nc : ℤ) := by
      have hreal : ((2 * nx + 1 : ℤ) : ℝ) = ((2 * nc : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra a b ha hb hlt
  · exact hcontra b a hb ha hgt

/-- Uniqueness of continuous angle lifts on `I = unitInterval` up to an additive integer. -/
private lemma angleLift_sub_const {α : I → ℂ} (hα : ∀ t, α t ≠ 0)
    {θ₁ θ₂ : I → ℝ} (h₁ : Continuous θ₁) (h₂ : Continuous θ₂)
    (heq₁ : ∀ t, (‖α t‖ : ℂ) * unitExp (θ₁ t) = α t)
    (heq₂ : ∀ t, (‖α t‖ : ℂ) * unitExp (θ₂ t) = α t) :
    ∀ t : I, θ₁ t - θ₂ t = θ₁ 0 - θ₂ 0 := by
  have hint : ∀ t : I, ∃ n : ℤ, θ₁ t - θ₂ t = n := fun t ↦ by
    have hn : (‖α t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hα t))
    have h12 : unitExp (θ₁ t) = unitExp (θ₂ t) :=
      mul_left_cancel₀ hn ((heq₁ t).trans (heq₂ t).symm)
    exact (unitExp_eq_iff _ _).mp h12
  let g : ℝ → ℝ := fun x ↦ θ₁ (Set.projIcc 0 1 zero_le_one x) - θ₂ (Set.projIcc 0 1 zero_le_one x)
  have hg : ContinuousOn g (Icc 0 1) :=
    ((h₁.comp continuous_projIcc).sub (h₂.comp continuous_projIcc)).continuousOn
  intro t
  have h := eq_of_continuous_int_valued isPreconnected_Icc hg (fun x _ ↦ hint _)
    t.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
  simpa [g, Set.projIcc_of_mem zero_le_one t.2, Set.projIcc_left] using h

/-- Existence of a continuous real angle lift for any continuous nowhere-zero path `α : I → ℂ`. -/
private lemma exists_angleLift {α : I → ℂ} (hcont : Continuous α) (hα : ∀ t, α t ≠ 0) :
    ∃ θ : I → ℝ, Continuous θ ∧ ∀ t : I, (‖α t‖ : ℂ) * unitExp (θ t) = α t := by
  -- Positive minimum norm on compact `I`.
  have hmin : ∃ m : ℝ, 0 < m ∧ ∀ t : I, m ≤ ‖α t‖ := by
    obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_norm.comp hcont).continuousOn
    exact ⟨‖α t₀‖, norm_pos_iff.mpr (hα t₀), fun t ↦ ht₀ (Set.mem_univ t)⟩
  obtain ⟨m, hm_pos, hm_le⟩ := hmin
  -- Uniform continuity on compact `I`.
  have huc := isCompact_univ.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc m hm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < 1 / δ := by positivity
    have : (0 : ℝ) < N := this.trans hN
    exact_mod_cast this
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Construct a lift on `[0, k / N]` by induction on `k ≤ N`!
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ θ : I → ℝ, ContinuousOn θ {t : I | (t : ℝ) ≤ (k : ℝ) / (N : ℝ)} ∧
        ∀ t : I, (t : ℝ) ≤ (k : ℝ) / (N : ℝ) → (‖α t‖ : ℂ) * unitExp (θ t) = α t := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ (α 0).arg / (2 * Real.pi), continuousOn_const, fun t ht ↦ ?_⟩
      have ht0 : t = 0 := Subtype.ext (le_antisymm (by simpa using ht) t.2.1)
      subst ht0; exact norm_mul_unitExp_arg (α 0)
    | succ k ih =>
      intro hkN
      obtain ⟨θ₀, hθ₀_cont, hθ₀_eq⟩ := ih (by omega)
      have hk_mem : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity,
          (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast (by omega : k ≤ N))⟩
      let tk : I := ⟨(k : ℝ) / (N : ℝ), hk_mem⟩
      let θ₁ : I → ℝ := fun t ↦ θ₀ tk + (α t / α tk).arg / (2 * Real.pi)
      let θ : I → ℝ := fun t ↦ if (t : ℝ) ≤ (k : ℝ) / (N : ℝ) then θ₀ t else θ₁ t
      have hre_pos : ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) →
          0 < (α t / α tk).re := fun t hlo hhi ↦ by
        apply re_pos_of_norm_div_sub_one_lt (hα tk)
        have hdist : dist t tk < δ := by
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
          have hsub : ((k + 1 : ℕ) : ℝ) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
            push_cast; ring
          linarith
        have hlt := hδ t (Set.mem_univ t) tk (Set.mem_univ tk) hdist
        rw [dist_eq_norm] at hlt
        exact hlt.trans_le (hm_le tk)
      have hθ₁_eq : ∀ t : I, (k : ℝ) / (N : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) →
          (‖α t‖ : ℂ) * unitExp (θ₁ t) = α t := fun t _ _ ↦ by
        dsimp only [θ₁]
        rw [unitExp_add, ← mul_assoc, unitExp_arg_eq_div_norm (div_ne_zero (hα t) (hα tk))]
        have htk : (‖α tk‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hα tk))
        have ht_n : (‖α t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hα t))
        have hαtk : α tk ≠ 0 := hα tk
        have h0 : unitExp (θ₀ tk) = α tk / (‖α tk‖ : ℂ) := by
          rw [eq_div_iff htk, mul_comm]; exact hθ₀_eq tk le_rfl
        rw [h0, norm_div]
        push_cast
        field_simp [htk, ht_n, hαtk]
      have hθ₁_tk : θ₁ tk = θ₀ tk := by
        dsimp only [θ₁]
        rw [div_self (hα tk), Complex.arg_one, zero_div, add_zero]
      have hθ₁_cont : ContinuousOn θ₁ {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧
          (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} := by
        intro t ht
        have hslit : α t / α tk ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos t ht.1 ht.2))
        have hdiv : ContinuousAt (fun s : I ↦ α s / α tk) t :=
          (hcont.continuousAt).div_const _
        have harg : ContinuousAt (fun s : I ↦ (α s / α tk).arg / (2 * Real.pi)) t :=
          ((Complex.continuousAt_arg hslit).comp (f := fun s : I ↦ α s / α tk) hdiv).div_const _
        exact (continuousAt_const.add harg).continuousWithinAt
      have hS_eq : {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} =
          {t : I | (t : ℝ) ≤ (k : ℝ) / (N : ℝ)} ∪
          {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        have hmono : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
          apply div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
        constructor
        · intro h
          rcases le_total (t : ℝ) ((k : ℝ) / (N : ℝ)) with hle | hge
          · exact Or.inl hle
          · exact Or.inr ⟨hge, h⟩
        · rintro (h | ⟨_, h⟩)
          · exact h.trans hmono
          · exact h
      have hθ_cont : ContinuousOn θ {t : I | (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} := by
        rw [hS_eq]
        have hcl₁ : IsClosed {t : I | (t : ℝ) ≤ (k : ℝ) / (N : ℝ)} :=
          isClosed_le continuous_subtype_val continuous_const
        have hcl₂ : IsClosed {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧
            (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} :=
          (isClosed_le continuous_const continuous_subtype_val).inter
            (isClosed_le continuous_subtype_val continuous_const)
        have hcont₁ : ContinuousOn θ {t : I | (t : ℝ) ≤ (k : ℝ) / (N : ℝ)} :=
          hθ₀_cont.congr fun t (ht : (t : ℝ) ≤ (k : ℝ) / (N : ℝ)) ↦ by simp [θ, ht]
        have hcont₂ : ContinuousOn θ {t : I | (k : ℝ) / (N : ℝ) ≤ (t : ℝ) ∧
            (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)} :=
          hθ₁_cont.congr fun t ht ↦ by
            dsimp only [θ]
            split_ifs with hle
            · have hteq : t = tk := Subtype.ext (le_antisymm hle ht.1)
              rw [hteq, hθ₁_tk]
            · rfl
        intro t ht
        rcases ht with ht₁ | ht₂
        · by_cases ht₂' : t ∈ {s : I | (k : ℝ) / (N : ℝ) ≤ (s : ℝ) ∧
              (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)}
          · exact (hcont₁ t ht₁).union (hcont₂ t ht₂')
          · have hopen : IsOpen ({s : I | (k : ℝ) / (N : ℝ) ≤ (s : ℝ) ∧
                (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ)})ᶜ := hcl₂.isOpen_compl
            exact (hcont₁ t ht₁).mono_of_mem_nhdsWithin (by
              filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht₂'), self_mem_nhdsWithin]
              intro s hs2 hsU
              exact hsU.resolve_right hs2)
        · by_cases ht₁' : t ∈ {s : I | (s : ℝ) ≤ (k : ℝ) / (N : ℝ)}
          · exact (hcont₁ t ht₁').union (hcont₂ t ht₂)
          · have hopen : IsOpen ({s : I | (s : ℝ) ≤ (k : ℝ) / (N : ℝ)})ᶜ := hcl₁.isOpen_compl
            exact (hcont₂ t ht₂).mono_of_mem_nhdsWithin (by
              filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht₁'), self_mem_nhdsWithin]
              intro s hs1 hsU
              exact hsU.resolve_left hs1)
      refine ⟨θ, hθ_cont, fun t ht ↦ ?_⟩
      dsimp only [θ]
      split_ifs with hle
      · exact hθ₀_eq t hle
      · push Not at hle; exact hθ₁_eq t hle.le ht
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := hind N le_rfl
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have huniv : {t : I | (t : ℝ) ≤ (N : ℝ) / (N : ℝ)} = Set.univ := by
    ext t; simp [div_self hNne, t.2.2]
  rw [huniv, continuousOn_univ] at hθ_cont
  exact ⟨θ, hθ_cont, fun t ↦ hθ_eq t (by rw [div_self hNne]; exact t.2.2)⟩

/-- Total real angle increment `θ 1 - θ 0` of a continuous nowhere-zero path `α : I → ℂ`. -/
private noncomputable def angleIncrement (α : I → ℂ) (hcont : Continuous α)
    (hα : ∀ t, α t ≠ 0) : ℝ :=
  let θ := (exists_angleLift hcont hα).choose
  θ 1 - θ 0

private lemma angleIncrement_eq_of_lift {α : I → ℂ} {hcont : Continuous α} {hα : ∀ t, α t ≠ 0}
    {θ : I → ℝ} (hθ : Continuous θ) (hθ_eq : ∀ t, (‖α t‖ : ℂ) * unitExp (θ t) = α t) :
    angleIncrement α hcont hα = θ 1 - θ 0 := by
  dsimp only [angleIncrement]
  have hspec := (exists_angleLift hcont hα).choose_spec
  have hconst := angleLift_sub_const hα hspec.1 hθ hspec.2 hθ_eq 1
  linarith

private lemma angleIncrement_neg {α : I → ℂ} (hcont : Continuous α) (hα : ∀ t, α t ≠ 0) :
    angleIncrement (fun t ↦ -α t) hcont.neg (fun t ↦ neg_ne_zero.mpr (hα t)) =
      angleIncrement α hcont hα := by
  obtain ⟨θ, hθ, hθ_eq⟩ := exists_angleLift hcont hα
  rw [angleIncrement_eq_of_lift hθ hθ_eq]
  have hθ' : Continuous (fun t ↦ θ t + 1 / 2) := hθ.add continuous_const
  have hθ'_eq : ∀ t, (‖-α t‖ : ℂ) * unitExp (θ t + 1 / 2) = -α t := fun t ↦ by
    rw [norm_neg, unitExp_add, unitExp_half, ← mul_assoc, hθ_eq t, mul_neg_one]
  rw [angleIncrement_eq_of_lift hθ' hθ'_eq]
  ring

/-- **Square homotopy invariance**: for any continuous nowhere-zero `D : I × I → ℂ`, the boundary
sum of real angle increments around `∂(I × I)` vanishes identically. -/
private lemma angleIncrement_square_zero {D : I × I → ℂ} (hD : Continuous D)
    (hD_ne : ∀ p : I × I, D p ≠ 0) :
    angleIncrement (fun s ↦ D (s, 0)) (hD.comp (continuous_id.prodMk continuous_const))
        (fun s ↦ hD_ne (s, 0)) +
      angleIncrement (fun t ↦ D (1, t)) (hD.comp (continuous_const.prodMk continuous_id))
        (fun t ↦ hD_ne (1, t)) -
      angleIncrement (fun s ↦ D (s, 1)) (hD.comp (continuous_id.prodMk continuous_const))
        (fun s ↦ hD_ne (s, 1)) -
      angleIncrement (fun t ↦ D (0, t)) (hD.comp (continuous_const.prodMk continuous_id))
        (fun t ↦ hD_ne (0, t)) = 0 := by
  -- Lift the left edge `t ↦ D (0, t)` to `θ₀ : I → ℝ`.
  obtain ⟨θ₀, hθ₀_cont, hθ₀_eq⟩ := exists_angleLift
    (hD.comp (continuous_const.prodMk continuous_id)) (fun t ↦ hD_ne (0, t))
  -- For each `t : I`, lift `s ↦ D (s, t)` uniquely pinned at `Θ 0 t = θ₀ t`!
  have hslice : ∀ t : I, ∃ ψ : I → ℝ, Continuous ψ ∧ ψ 0 = θ₀ t ∧
      ∀ s : I, (‖D (s, t)‖ : ℂ) * unitExp (ψ s) = D (s, t) := fun t ↦ by
    obtain ⟨ψ₀, hψ₀_cont, hψ₀_eq⟩ := exists_angleLift
      (hD.comp (continuous_id.prodMk continuous_const)) (fun s ↦ hD_ne (s, t))
    have hn : (‖D (0, t)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hD_ne (0, t)))
    have hu : unitExp (θ₀ t) = unitExp (ψ₀ 0) :=
      mul_left_cancel₀ hn ((hθ₀_eq t).trans (hψ₀_eq 0).symm)
    obtain ⟨n, hn_eq⟩ := (unitExp_eq_iff (θ₀ t) (ψ₀ 0)).mp hu
    refine ⟨fun s ↦ ψ₀ s + (n : ℝ), hψ₀_cont.add continuous_const, by linarith, fun s ↦ ?_⟩
    have hun : unitExp (ψ₀ s + (n : ℝ)) = unitExp (ψ₀ s) :=
      (unitExp_eq_iff _ _).mpr ⟨n, by ring⟩
    rw [hun]; exact hψ₀_eq s
  choose Θ hΘ_cont hΘ_zero hΘ_eq using hslice
  -- Show `t ↦ Θ t 1` is continuous on `I`!
  have hΘ1_cont : Continuous (fun t : I ↦ Θ t 1) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    -- Positive minimum norm along the slice `s ↦ D (s, t₀)`.
    obtain ⟨s₀, _, hs₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_norm.comp (hD.comp (continuous_id.prodMk continuous_const))).continuousOn
    have hm_pos : 0 < ‖D (s₀, t₀)‖ := norm_pos_iff.mpr (hD_ne (s₀, t₀))
    -- Uniform continuity of `D` on compact `I × I`.
    have huc := isCompact_univ.uniformContinuousOn_of_continuous hD.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc ‖D (s₀, t₀)‖ hm_pos
    -- Continuity of `θ₀` and `t ↦ arg (D (0, t) / D (0, t₀)) / (2π)` at `t₀`.
    have hθ₀_at := Metric.continuousAt_iff.mp (hθ₀_cont.continuousAt (x := t₀)) (1 / 4)
      (by norm_num)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hθ₀_at
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    -- On `Metric.ball t₀ δ`, `Θ t 1 = Θ t₀ 1 + (D (1, t) / D (1, t₀)).arg / (2 * π)`!
    have hnear : ∀ t : I, dist t t₀ < δ →
        Θ t 1 = Θ t₀ 1 + (D (1, t) / D (1, t₀)).arg / (2 * Real.pi) := by
      intro t ht
      have hre_all : ∀ s : I, 0 < (D (s, t) / D (s, t₀)).re := fun s ↦ by
        apply re_pos_of_norm_div_sub_one_lt (hD_ne (s, t₀))
        have hdist_p : dist (s, t) (s, t₀) < δ₁ := by
          rw [Prod.dist_eq, _root_.dist_self, max_eq_right dist_nonneg]
          exact ht.trans_le (min_le_left _ _)
        have hlt := hδ₁ (s, t) (Set.mem_univ _) (s, t₀) (Set.mem_univ _) hdist_p
        rw [dist_eq_norm] at hlt
        exact hlt.trans_le (hs₀ (Set.mem_univ s))
      let g : I → ℝ := fun s ↦ Θ t₀ s + (D (s, t) / D (s, t₀)).arg / (2 * Real.pi)
      have hg_cont : Continuous g := by
        refine (hΘ_cont t₀).add (Continuous.div_const ?_ _)
        rw [continuous_iff_continuousAt]
        intro s
        have hslit : D (s, t) / D (s, t₀) ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (hre_all s))
        have hdiv : ContinuousAt (fun s' : I ↦ D (s', t) / D (s', t₀)) s :=
          ((hD.comp (continuous_id.prodMk continuous_const)).continuousAt).div
            ((hD.comp (continuous_id.prodMk continuous_const)).continuousAt) (hD_ne (s, t₀))
        exact (Complex.continuousAt_arg hslit).comp (f := fun s' : I ↦ D (s', t) / D (s', t₀)) hdiv
      have hg_eq : ∀ s : I, (‖D (s, t)‖ : ℂ) * unitExp (g s) = D (s, t) := fun s ↦ by
        dsimp only [g]
        rw [unitExp_add, ← mul_assoc,
          unitExp_arg_eq_div_norm (div_ne_zero (hD_ne (s, t)) (hD_ne (s, t₀)))]
        have hns : (‖D (s, t₀)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hD_ne (s, t₀)))
        have hnst : (‖D (s, t)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hD_ne (s, t)))
        have hDs : D (s, t₀) ≠ 0 := hD_ne (s, t₀)
        have h0 : unitExp (Θ t₀ s) = D (s, t₀) / (‖D (s, t₀)‖ : ℂ) := by
          rw [eq_div_iff hns, mul_comm]; exact hΘ_eq t₀ s
        rw [h0, norm_div]; push_cast; field_simp [hns, hnst, hDs]
      have hdiff := angleLift_sub_const (fun s ↦ hD_ne (s, t)) (hΘ_cont t) hg_cont
        (hΘ_eq t) hg_eq 1
      -- Show `Θ t 0 - g 0 = 0`: it is an integer with `|Θ t 0 - g 0| < 1/2`!
      have hint0 : ∃ n : ℤ, Θ t 0 - g 0 = n := by
        have hn : (‖D (0, t)‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hD_ne (0, t)))
        exact (unitExp_eq_iff _ _).mp (mul_left_cancel₀ hn ((hΘ_eq t 0).trans (hg_eq 0).symm))
      obtain ⟨n, hn⟩ := hint0
      have hθ0_small : |Θ t 0 - Θ t₀ 0| < 1 / 4 := by
        rw [hΘ_zero t, hΘ_zero t₀, ← Real.dist_eq]
        exact hδ₂ (ht.trans_le (min_le_right _ _))
      have harg_small : |(D (0, t) / D (0, t₀)).arg / (2 * Real.pi)| < 1 / 4 :=
        abs_arg_div_two_pi_lt_quarter (hre_all 0)
      have habs : |(n : ℝ)| < 1 / 2 := by
        rw [← hn]
        have hsub : Θ t 0 - g 0 =
          (Θ t 0 - Θ t₀ 0) - (D (0, t) / D (0, t₀)).arg / (2 * Real.pi) := by
          dsimp only [g]; ring
        rw [hsub]
        exact (abs_sub _ _).trans_lt (by linarith)
      have hn0 : n = 0 := by
        rw [abs_lt] at habs
        have h1 : (-1 : ℤ) < n := by
          have : ((-1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have h2 : n < (1 : ℤ) := by
          have : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      rw [hn0, Int.cast_zero] at hn
      dsimp only [g] at hdiff
      linarith
    have hcont_rhs : ContinuousAt
        (fun t : I ↦ Θ t₀ 1 + (D (1, t) / D (1, t₀)).arg / (2 * Real.pi)) t₀ := by
      refine continuousAt_const.add (ContinuousAt.div_const ?_ _)
      have hslit : D (1, t₀) / D (1, t₀) ∈ Complex.slitPlane := by
        rw [div_self (hD_ne (1, t₀))]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl zero_lt_one)
      have hdiv : ContinuousAt (fun t : I ↦ D (1, t) / D (1, t₀)) t₀ :=
        ((hD.comp (continuous_const.prodMk continuous_id)).continuousAt).div_const _
      exact (Complex.continuousAt_arg hslit).comp (f := fun t : I ↦ D (1, t) / D (1, t₀)) hdiv
    exact hcont_rhs.congr (by
      filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
      exact (hnear t (Metric.mem_ball.mp ht)).symm)
  -- Evaluate all four boundary angle increments using our lifts!
  have hθ₀_eq' : ∀ t : I, (‖D (0, t)‖ : ℂ) * unitExp (θ₀ t) = D (0, t) := hθ₀_eq
  rw [angleIncrement_eq_of_lift (hΘ_cont 0) (hΘ_eq 0),
    angleIncrement_eq_of_lift hΘ1_cont (fun t ↦ hΘ_eq t 1),
    angleIncrement_eq_of_lift (hΘ_cont 1) (hΘ_eq 1),
    angleIncrement_eq_of_lift hθ₀_cont hθ₀_eq',
    hΘ_zero 0, hΘ_zero 1]
  ring

end AngleLift

/-! ### 2. Strong Hanani–Tutte for $K_{3,3}$ and Planar Host-Graph Obstruction -/

section HananiTutteK33

/-- **Strong Hanani–Tutte Theorem for $K_{3,3}$**: no six points `p, q : Fin 3 → ℂ` and nine
continuous curves `γ i j : Path (p i) (q j)` can have pairwise disjoint ranges across all
vertex-disjoint edge pairs (`i₁ ≠ i₂ ∧ j₁ ≠ j₂`). -/
theorem not_exists_disjoint_edge_curves_k33
    (p q : Fin 3 → ℂ) (γ : ∀ i j : Fin 3, _root_.Path (p i) (q j))
    (hdisj : ∀ ⦃i₁ j₁ i₂ j₂ : Fin 3⦄, i₁ ≠ i₂ → j₁ ≠ j₂ →
      Disjoint (Set.range (γ i₁ j₁)) (Set.range (γ i₂ j₂))) :
    False := by
  let f : Fin 3 ⊕ Fin 3 → ℂ := Sum.elim p q
  -- For any edge `(i, j)` and any vertex `w ∉ {inl i, inr j}`, `f w ∉ range (γ i j)`.
  have havoid : ∀ (i j : Fin 3) (w : Fin 3 ⊕ Fin 3),
      w ≠ Sum.inl i → w ≠ Sum.inr j → ∀ s : I, γ i j s ≠ f w := by
    intro i j w hwi hwj s heq
    rcases w with i' | j'
    · have hi : i ≠ i' := fun h ↦ hwi (by rw [h])
      obtain ⟨j', hj⟩ : ∃ j' : Fin 3, j ≠ j' := by
        fin_cases j <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      exact Set.disjoint_left.mp (hdisj hi hj) ⟨s, heq⟩ ⟨0, (γ i' j').source⟩
    · have hj : j ≠ j' := fun h ↦ hwj (by rw [h])
      obtain ⟨i', hi⟩ : ∃ i' : Fin 3, i ≠ i' := by
        fin_cases i <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      exact Set.disjoint_left.mp (hdisj hi hj) ⟨s, heq⟩ ⟨1, (γ i' j').target⟩
  -- Consequently, `f` is injective on `Fin 3 ⊕ Fin 3`!
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    rcases u with i | j <;> rcases v with i' | j'
    · exact havoid i 0 (Sum.inl i') (fun h ↦ hne (by rw [h])) Sum.inl_ne_inr 0
        ((γ i 0).source.trans huv)
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, j₀ ≠ j' := by
        fin_cases j' <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      exact havoid i j₀ (Sum.inr j') Sum.inr_ne_inl (fun h ↦ hj₀ (Sum.inr.inj h).symm) 0
        ((γ i j₀).source.trans huv)
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, i₀ ≠ i' := by
        fin_cases i' <;> first | exact ⟨1, by decide⟩ | exact ⟨0, by decide⟩
      exact havoid i₀ j (Sum.inl i') (fun h ↦ hi₀ (Sum.inl.inj h).symm) Sum.inl_ne_inr 1
        ((γ i₀ j).target.trans huv)
    · exact havoid 0 j (Sum.inr j') Sum.inr_ne_inl (fun h ↦ hne (by rw [h])) 1
        ((γ 0 j).target.trans huv)
  -- Fixed linear order on `Fin 3 ⊕ Fin 3`: `inl 0 < inl 1 < inl 2 < inr 0 < inr 1 < inr 2`.
  let ord : Fin 3 ⊕ Fin 3 → ℕ
    | Sum.inl i => i.1
    | Sum.inr j => 3 + j.1
  have hord_inj : Function.Injective ord := by
    rintro (i | j) (i' | j') h <;> dsimp [ord] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  -- Reference angles `θ(u, v)` for `u ≠ v` with `θ(v, u) = θ(u, v) + 1/2` when `ord u < ord v`.
  let θ : (Fin 3 ⊕ Fin 3) → (Fin 3 ⊕ Fin 3) → ℝ := fun u v ↦
    if ord u < ord v then (f v - f u).arg / (2 * Real.pi)
    else (f u - f v).arg / (2 * Real.pi) + 1 / 2
  have hθ_exp : ∀ u v : Fin 3 ⊕ Fin 3, u ≠ v →
      (‖f v - f u‖ : ℂ) * unitExp (θ u v) = f v - f u := fun u v huv ↦ by
    dsimp only [θ]
    split_ifs with hlt
    · exact norm_mul_unitExp_arg (f v - f u)
    · rw [unitExp_add, unitExp_half, ← mul_assoc, norm_sub_rev,
        norm_mul_unitExp_arg (f u - f v), mul_neg_one, neg_sub]
  have hθ_antisymm : ∀ u v : Fin 3 ⊕ Fin 3, ord u < ord v → θ u v - θ v u = -(1 / 2 : ℝ) := by
    intro u v hlt
    have hnot : ¬ ord v < ord u := by omega
    simp only [θ, hlt, hnot, ↓reduceIte]
    ring
  -- Edge-vertex angle increment `φ i j w` (for `w ∉ {inl i, inr j}`).
  let φ : ∀ (i j : Fin 3) (w : Fin 3 ⊕ Fin 3), w ≠ Sum.inl i → w ≠ Sum.inr j → ℝ :=
    fun i j w hwi hwj ↦
      angleIncrement (fun s ↦ γ i j s - f w) ((γ i j).continuous.sub continuous_const)
        (fun s ↦ sub_ne_zero.mpr (havoid i j w hwi hwj s))
  -- Integer defect `kInt i j w : ℤ` satisfying `φ i j w = kInt i j w + θ w (inr j) - θ w (inl i)`.
  have hk_ex : ∀ (i j : Fin 3) (w : Fin 3 ⊕ Fin 3) (hwi : w ≠ Sum.inl i) (hwj : w ≠ Sum.inr j),
      ∃ k : ℤ, φ i j w hwi hwj - (θ w (Sum.inr j) - θ w (Sum.inl i)) = (k : ℝ) := by
    intro i j w hwi hwj
    obtain ⟨ψ, hψ_cont, hψ_eq⟩ := exists_angleLift
      ((γ i j).continuous.sub continuous_const) (fun s ↦ sub_ne_zero.mpr (havoid i j w hwi hwj s))
    have hφ_eq : φ i j w hwi hwj = ψ 1 - ψ 0 := angleIncrement_eq_of_lift hψ_cont hψ_eq
    have h0_eq : unitExp (ψ 0) = unitExp (θ w (Sum.inl i)) := by
      have h1 := hψ_eq 0
      simp only [Pi.sub_apply, (γ i j).source] at h1
      have h2 := hθ_exp w (Sum.inl i) hwi
      have hn : (‖p i - f w‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hf_inj.ne hwi.symm)))
      exact mul_left_cancel₀ hn (h1.trans h2.symm)
    have h1_eq : unitExp (ψ 1) = unitExp (θ w (Sum.inr j)) := by
      have h1 := hψ_eq 1
      simp only [Pi.sub_apply, (γ i j).target] at h1
      have h2 := hθ_exp w (Sum.inr j) hwj
      have hn : (‖q j - f w‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hf_inj.ne hwj.symm)))
      exact mul_left_cancel₀ hn (h1.trans h2.symm)
    obtain ⟨n₀, hn₀⟩ := (unitExp_eq_iff _ _).mp h0_eq
    obtain ⟨n₁, hn₁⟩ := (unitExp_eq_iff _ _).mp h1_eq
    refine ⟨n₁ - n₀, ?_⟩
    rw [hφ_eq]; push_cast; linarith
  -- Pack `kInt` as a total function `Fin 3 → Fin 3 → (Fin 3 ⊕ Fin 3) → ℤ` (default `0` if
  -- incident).
  let kInt : Fin 3 → Fin 3 → (Fin 3 ⊕ Fin 3) → ℤ := fun i j w ↦
    if h : w ≠ Sum.inl i ∧ w ≠ Sum.inr j then (hk_ex i j w h.1 h.2).choose else 0
  have hkInt_spec : ∀ (i j : Fin 3) (w : Fin 3 ⊕ Fin 3)
      (hwi : w ≠ Sum.inl i) (hwj : w ≠ Sum.inr j),
      φ i j w hwi hwj = (kInt i j w : ℝ) + θ w (Sum.inr j) - θ w (Sum.inl i) := by
    intro i j w hwi hwj
    have hsp := (hk_ex i j w hwi hwj).choose_spec
    have hkeq : kInt i j w = (hk_ex i j w hwi hwj).choose := by simp [kInt, hwi, hwj]
    rw [hkeq]; linarith
  -- Zero-winding equation for every disjoint edge pair `(i₁, j₁), (i₂, j₂)` with `i₁ < i₂, j₁ ≠
  -- j₂`!
  have hpair_eq : ∀ (i₁ j₁ i₂ j₂ : Fin 3), i₁ < i₂ → j₁ ≠ j₂ →
      kInt i₁ j₁ (Sum.inl i₂) - kInt i₁ j₁ (Sum.inr j₂) +
        kInt i₂ j₂ (Sum.inr j₁) - kInt i₂ j₂ (Sum.inl i₁) =
        if j₁ < j₂ then (1 : ℤ) else 0 := by
    intro i₁ j₁ i₂ j₂ hi hj
    have hi_ne : i₁ ≠ i₂ := ne_of_lt hi
    let D : I × I → ℂ := fun st ↦ γ i₁ j₁ st.1 - γ i₂ j₂ st.2
    have hD_cont : Continuous D :=
      ((γ i₁ j₁).continuous.comp continuous_fst).sub ((γ i₂ j₂).continuous.comp continuous_snd)
    have hD_ne : ∀ st : I × I, D st ≠ 0 := fun st heq ↦
      Set.disjoint_left.mp (hdisj hi_ne hj) ⟨st.1, sub_eq_zero.mp heq⟩ ⟨st.2, rfl⟩
    have hsq := angleIncrement_square_zero hD_cont hD_ne
    -- Identify all four boundary increments with `φ`!
    have hbot : angleIncrement (fun s ↦ D (s, 0))
          (hD_cont.comp (continuous_id.prodMk continuous_const)) (fun s ↦ hD_ne (s, 0)) =
        φ i₁ j₁ (Sum.inl i₂) (fun h ↦ hi_ne (Sum.inl.inj h).symm) Sum.inl_ne_inr := by
      dsimp only [φ]
      congr 1; ext s; dsimp [D, f]; rw [(γ i₂ j₂).source]
    have htop : angleIncrement (fun s ↦ D (s, 1))
          (hD_cont.comp (continuous_id.prodMk continuous_const)) (fun s ↦ hD_ne (s, 1)) =
        φ i₁ j₁ (Sum.inr j₂) Sum.inr_ne_inl (fun h ↦ hj (Sum.inr.inj h).symm) := by
      dsimp only [φ]
      congr 1; ext s; dsimp [D, f]; rw [(γ i₂ j₂).target]
    have hright : angleIncrement (fun t ↦ D (1, t))
          (hD_cont.comp (continuous_const.prodMk continuous_id)) (fun t ↦ hD_ne (1, t)) =
        φ i₂ j₂ (Sum.inr j₁) Sum.inr_ne_inl (fun h ↦ hj (Sum.inr.inj h)) := by
      have hfun : (fun t ↦ D (1, t)) = (fun t ↦ -(γ i₂ j₂ t - f (Sum.inr j₁))) := by
        ext t; dsimp [D, f]; rw [(γ i₁ j₁).target]; ring
      dsimp only [φ]
      trans angleIncrement (fun t ↦ -(γ i₂ j₂ t - f (Sum.inr j₁)))
        ((γ i₂ j₂).continuous.sub continuous_const).neg
        (fun t ↦ neg_ne_zero.mpr (sub_ne_zero.mpr
          (havoid i₂ j₂ (Sum.inr j₁) Sum.inr_ne_inl (fun h ↦ hj (Sum.inr.inj h)) t)))
      · congr 1
      · exact angleIncrement_neg _ _
    have hleft : angleIncrement (fun t ↦ D (0, t))
          (hD_cont.comp (continuous_const.prodMk continuous_id)) (fun t ↦ hD_ne (0, t)) =
        φ i₂ j₂ (Sum.inl i₁) (fun h ↦ hi_ne (Sum.inl.inj h)) Sum.inl_ne_inr := by
      have hfun : (fun t ↦ D (0, t)) = (fun t ↦ -(γ i₂ j₂ t - f (Sum.inl i₁))) := by
        ext t; dsimp [D, f]; rw [(γ i₁ j₁).source]; ring
      dsimp only [φ]
      trans angleIncrement (fun t ↦ -(γ i₂ j₂ t - f (Sum.inl i₁)))
        ((γ i₂ j₂).continuous.sub continuous_const).neg
        (fun t ↦ neg_ne_zero.mpr (sub_ne_zero.mpr
          (havoid i₂ j₂ (Sum.inl i₁) (fun h ↦ hi_ne (Sum.inl.inj h)) Sum.inl_ne_inr t)))
      · congr 1
      · exact angleIncrement_neg _ _
    rw [hbot, hright, htop, hleft] at hsq
    simp only [hkInt_spec] at hsq
    have h1 : θ (Sum.inl i₂) (Sum.inr j₁) - θ (Sum.inr j₁) (Sum.inl i₂) = -(1 / 2 : ℝ) :=
      hθ_antisymm (Sum.inl i₂) (Sum.inr j₁) (by change i₂.1 < 3 + j₁.1; have := i₂.isLt; omega)
    have h2 : θ (Sum.inl i₁) (Sum.inl i₂) - θ (Sum.inl i₂) (Sum.inl i₁) = -(1 / 2 : ℝ) :=
      hθ_antisymm (Sum.inl i₁) (Sum.inl i₂) (by change i₁.1 < i₂.1; exact Fin.lt_def.mp hi)
    have h3 : θ (Sum.inl i₁) (Sum.inr j₂) - θ (Sum.inr j₂) (Sum.inl i₁) = -(1 / 2 : ℝ) :=
      hθ_antisymm (Sum.inl i₁) (Sum.inr j₂) (by change i₁.1 < 3 + j₂.1; have := i₁.isLt; omega)
    split_ifs with hlt
    · have h4 : θ (Sum.inr j₁) (Sum.inr j₂) - θ (Sum.inr j₂) (Sum.inr j₁) = -(1 / 2 : ℝ) :=
        hθ_antisymm (Sum.inr j₁) (Sum.inr j₂)
          (by change 3 + j₁.1 < 3 + j₂.1; have := Fin.lt_def.mp hlt; omega)
      have hreal : ((kInt i₁ j₁ (Sum.inl i₂) - kInt i₁ j₁ (Sum.inr j₂) +
          kInt i₂ j₂ (Sum.inr j₁) - kInt i₂ j₂ (Sum.inl i₁) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal
    · have hgt : j₂ < j₁ := lt_of_le_of_ne (not_lt.mp hlt) hj.symm
      have h4 : θ (Sum.inr j₂) (Sum.inr j₁) - θ (Sum.inr j₁) (Sum.inr j₂) = -(1 / 2 : ℝ) :=
        hθ_antisymm (Sum.inr j₂) (Sum.inr j₁)
          (by change 3 + j₂.1 < 3 + j₁.1; have := Fin.lt_def.mp hgt; omega)
      have hreal : ((kInt i₁ j₁ (Sum.inl i₂) - kInt i₁ j₁ (Sum.inr j₂) +
          kInt i₂ j₂ (Sum.inr j₁) - kInt i₂ j₂ (Sum.inl i₁) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hreal
  -- Sum all 18 equations over `(i₁ < i₂, j₁ ≠ j₂)`: LHS is `0 mod 2`, RHS is `9 ≡ 1 mod 2`!
  have he01_01 := hpair_eq 0 0 1 1 (by decide) (by decide)
  have he01_02 := hpair_eq 0 0 1 2 (by decide) (by decide)
  have he01_10 := hpair_eq 0 1 1 0 (by decide) (by decide)
  have he01_12 := hpair_eq 0 1 1 2 (by decide) (by decide)
  have he01_20 := hpair_eq 0 2 1 0 (by decide) (by decide)
  have he01_21 := hpair_eq 0 2 1 1 (by decide) (by decide)
  have he02_01 := hpair_eq 0 0 2 1 (by decide) (by decide)
  have he02_02 := hpair_eq 0 0 2 2 (by decide) (by decide)
  have he02_10 := hpair_eq 0 1 2 0 (by decide) (by decide)
  have he02_12 := hpair_eq 0 1 2 2 (by decide) (by decide)
  have he02_20 := hpair_eq 0 2 2 0 (by decide) (by decide)
  have he02_21 := hpair_eq 0 2 2 1 (by decide) (by decide)
  have he12_01 := hpair_eq 1 0 2 1 (by decide) (by decide)
  have he12_02 := hpair_eq 1 0 2 2 (by decide) (by decide)
  have he12_10 := hpair_eq 1 1 2 0 (by decide) (by decide)
  have he12_12 := hpair_eq 1 1 2 2 (by decide) (by decide)
  have he12_20 := hpair_eq 1 2 2 0 (by decide) (by decide)
  have he12_21 := hpair_eq 1 2 2 1 (by decide) (by decide)
  have hlt01 : (0 : Fin 3) < 1 := by decide
  have hlt02 : (0 : Fin 3) < 2 := by decide
  have hlt12 : (1 : Fin 3) < 2 := by decide
  have hnlt10 : ¬ ((1 : Fin 3) < 0) := by decide
  have hnlt20 : ¬ ((2 : Fin 3) < 0) := by decide
  have hnlt21 : ¬ ((2 : Fin 3) < 1) := by decide
  simp only [hlt01, hlt02, hnlt10, ↓reduceIte] at he01_01 he01_02 he01_10
  simp only [hlt12, hnlt20, hnlt21, ↓reduceIte] at he01_12 he01_20 he01_21
  simp only [hlt01, hlt02, hnlt10, ↓reduceIte] at he02_01 he02_02 he02_10
  simp only [hlt12, hnlt20, hnlt21, ↓reduceIte] at he02_12 he02_20 he02_21
  simp only [hlt01, hlt02, hnlt10, ↓reduceIte] at he12_01 he12_02 he12_10
  simp only [hlt12, hnlt20, hnlt21, ↓reduceIte] at he12_12 he12_20 he12_21
  omega

/-- **Planar host-graph $K_{3,3}$ disjoint-crossing obstruction**: in any topologically planar
graph `G₀`, given 6 nonempty vertex subsets `R_a i, R_b j` and 9 connected subgraphs `Q i j`
containing `R_a i ∪ R_b j`, there exist vertex-disjoint edges `(i₁, j₁), (i₂, j₂)` (`i₁ ≠ i₂`,
`j₁ ≠ j₂`) whose subgraphs intersect (`(Q i₁ j₁ ∩ Q i₂ j₂).Nonempty`). -/
theorem exists_disjoint_crossing_k33_of_planar {V₀ : Type*} [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} (hPlan : G₀.IsTopologicallyPlanar)
    (R_a R_b : Fin 3 → Finset V₀) (Q : Fin 3 → Fin 3 → Finset V₀)
    (hRa : ∀ i, (R_a i).Nonempty) (hRb : ∀ j, (R_b j).Nonempty)
    (hQ_sub_a : ∀ i j, R_a i ⊆ Q i j) (hQ_sub_b : ∀ i j, R_b j ⊆ Q i j)
    (hQ_conn : ∀ i j, (G₀.induce (Q i j : Set V₀)).Connected) :
    ∃ i₁ j₁ i₂ j₂ : Fin 3, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧ (Q i₁ j₁ ∩ Q i₂ j₂).Nonempty := by
  by_contra hnone; push Not at hnone
  obtain ⟨ν, γ₀, hD⟩ := isTopologicallyPlanar_iff.mp hPlan
  let a : Fin 3 → V₀ := fun i ↦ (hRa i).choose
  let b : Fin 3 → V₀ := fun j ↦ (hRb j).choose
  have ha_mem : ∀ i j, a i ∈ Q i j := fun i j ↦ hQ_sub_a i j (hRa i).choose_spec
  have hb_mem : ∀ i j, b j ∈ Q i j := fun i j ↦ hQ_sub_b i j (hRb j).choose_spec
  -- Pick a walk in `G₀[Q i j]` from `a i` to `b j` and embed it in `ℂ` via `walkPath`!
  have hwalk_ex : ∀ i j : Fin 3,
      ∃ w : G₀.Walk (a i) (b j), ∀ v ∈ w.support, v ∈ Q i j := fun i j ↦ by
    obtain ⟨w⟩ := (hQ_conn i j).preconnected ⟨a i, ha_mem i j⟩ ⟨b j, hb_mem i j⟩
    let f : G₀.induce (Q i j : Set V₀) →g G₀ := ⟨Subtype.val, fun h ↦ h⟩
    refine ⟨w.map f, fun v hv ↦ ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨x, _, rfl⟩ := hv
    exact x.2
  choose w hw_mem using hwalk_ex
  let γ : ∀ i j : Fin 3, _root_.Path (ν (a i)) (ν (b j)) :=
    fun i j ↦ walkPath γ₀ (w i j)
  -- Helper: every point in `range (walkPath γ₀ p)` is either `ν v` for `v ∈ p.support` or in
  -- `γ₀ h '' Ioo 0 1` for an edge `h : G₀.Adj u v` with `u, v ∈ p.support`.
  have hwalk_pt : ∀ {u v : V₀} (p : G₀.Walk u v) (z : ℂ), z ∈ Set.range (walkPath γ₀ p) →
      (∃ x ∈ p.support, z = ν x) ∨
        ∃ (x y : V₀) (h : G₀.Adj x y), x ∈ p.support ∧ y ∈ p.support ∧
          z ∈ γ₀ h '' Ioo (0 : I) 1 := by
    intro u v p
    induction p with
    | nil =>
      intro z hz
      rw [walkPath_nil] at hz
      obtain ⟨_, rfl⟩ := hz
      exact Or.inl ⟨_, SimpleGraph.Walk.start_mem_support _, rfl⟩
    | @cons x y d hxy p' ih =>
      intro z hz
      cases p' with
      | nil =>
        rw [walkPath_cons_nil] at hz
        obtain ⟨t, rfl⟩ := hz
        by_cases ht0 : t = 0
        · subst ht0; exact Or.inl ⟨x, by simp, (γ₀ hxy).source⟩
        · by_cases ht1 : t = 1
          · subst ht1; exact Or.inl ⟨y, by simp, (γ₀ hxy).target⟩
          · exact Or.inr ⟨x, y, hxy, by simp, by simp,
              ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩⟩
      | cons hyz p'' =>
        rw [walkPath_cons_cons, _root_.Path.trans_range] at hz
        rcases hz with hz1 | hz2
        · obtain ⟨t, rfl⟩ := hz1
          by_cases ht0 : t = 0
          · subst ht0; exact Or.inl ⟨x, by simp, (γ₀ hxy).source⟩
          · by_cases ht1 : t = 1
            · subst ht1; exact Or.inl ⟨y, by simp, (γ₀ hxy).target⟩
            · exact Or.inr ⟨x, y, hxy, by simp, by simp,
                ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩⟩
        · rcases ih z hz2 with ⟨v', hv', rfl⟩ | ⟨x', y', h', hx', hy', hz'⟩
          · exact Or.inl ⟨v', List.mem_cons_of_mem x hv', rfl⟩
          · exact Or.inr ⟨x', y', h', List.mem_cons_of_mem x hx',
              List.mem_cons_of_mem x hy', hz'⟩
  -- Prove disjoint ranges for `i₁ ≠ i₂, j₁ ≠ j₂`, contradicting
  -- `not_exists_disjoint_edge_curves_k33`!
  apply not_exists_disjoint_edge_curves_k33 (fun i ↦ ν (a i)) (fun j ↦ ν (b j)) γ
  intro i₁ j₁ i₂ j₂ hi hj
  have hQdisj : Disjoint (Q i₁ j₁) (Q i₂ j₂) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (hnone i₁ j₁ i₂ j₂ hi hj)
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  rcases hwalk_pt (w i₁ j₁) z hz₁ with ⟨x₁, hx₁, rfl⟩ | ⟨u₁, v₁, h₁, hu₁, hv₁, hz₁'⟩ <;>
    rcases hwalk_pt (w i₂ j₂) _ hz₂ with ⟨x₂, hx₂, heq⟩ | ⟨u₂, v₂, h₂, hu₂, hv₂, hz₂'⟩
  · have hx_eq : x₁ = x₂ := hD.injective_vertex heq
    exact Finset.disjoint_left.mp hQdisj (hw_mem i₁ j₁ x₁ hx₁) (hx_eq ▸ hw_mem i₂ j₂ x₂ hx₂)
  · exact hD.vertex_notMem_image_Ioo h₂ x₁ hz₂'
  · exact hD.vertex_notMem_image_Ioo h₁ x₂ (heq ▸ hz₁')
  · have hne_e : s(u₁, v₁) ≠ s(u₂, v₂) := fun heq ↦ by
      have hu₁Q : u₁ ∈ Q i₁ j₁ := hw_mem i₁ j₁ u₁ hu₁
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Finset.disjoint_left.mp hQdisj hu₁Q (hw_mem i₂ j₂ u₁ hu₂)
      · exact Finset.disjoint_left.mp hQdisj hu₁Q (hw_mem i₂ j₂ u₁ hv₂)
    exact Set.disjoint_left.mp (hD.disjoint_image_Ioo h₁ h₂ hne_e) hz₁' hz₂'

end HananiTutteK33

end Papers.arxiv_2403_04905

end

