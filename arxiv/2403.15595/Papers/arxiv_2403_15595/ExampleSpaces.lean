module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.Errata
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Papers.arxiv_2403_15595.DegreeImplications

/-!
# Planar and Complex Example Continua for `arXiv:2403.15595v1`

Constructs the concrete planar and complex metric continua used across the examples in
`arXiv:2403.15595v1` under standard Lean axioms: the harmonic fan, the shrinking
harmonic fan $F_\omega$, the one-sided and two-sided topologist's sine
curves (`\label{dosenos}`, `main.tex` L1034), and the spiral compactification of `[1, ∞)` with
remainder $\mathcal{S}^1$ (`\label{igualpenultimoejemplo}`, `main.tex` L638).
-/

public section
namespace Papers.arxiv_2403_15595
open Set Function TopologicalSpace Topology

private lemma isClosed_fanUnion {B₀ : Set (ℝ × ℝ)} {b : ℕ → ℝ}
    (hB₀ : ∀ p ∈ B₀, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0) (hb : ∀ n, 1 ≤ n → b n ≤ 1)
    (hy0_mem : ∀ x ∈ Icc (0 : ℝ) 1, (x, 0) ∈ closure (B₀ ∪
      ⋃ (n : ℕ) (_ : 1 ≤ n), {p | p.1 ∈ Icc 0 (b n) ∧ (n : ℝ) * p.2 = p.1}) → (x, 0) ∈ B₀) :
    IsClosed (B₀ ∪ ⋃ (n : ℕ) (_ : 1 ≤ n), {p | p.1 ∈ Icc 0 (b n) ∧ (n : ℝ) * p.2 = p.1}) ∧
      (B₀ ∪ ⋃ (n : ℕ) (_ : 1 ≤ n), {p | p.1 ∈ Icc 0 (b n) ∧ (n : ℝ) * p.2 = p.1}) ⊆
        Icc 0 1 ×ˢ Icc 0 1 := by
  let F := B₀ ∪ ⋃ (n : ℕ) (_ : 1 ≤ n), {p : ℝ × ℝ | p.1 ∈ Icc 0 (b n) ∧ (n : ℝ) * p.2 = p.1}
  have hbox : F ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
    rintro ⟨x, y⟩ (hB | hR)
    · obtain ⟨hx, hy⟩ := hB₀ _ hB; dsimp at hx hy ⊢; subst hy; exact ⟨hx, le_rfl, zero_le_one⟩
    · simp only [mem_iUnion, exists_prop] at hR; obtain ⟨n, hn1, hx, hny⟩ := hR
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hx1 : x ≤ 1 := hx.2.trans (hb n hn1); dsimp at hx hny ⊢
      exact ⟨⟨hx.1, hx1⟩, by nlinarith [hx.1], by nlinarith [hx.1]⟩
  refine ⟨closure_subset_iff_isClosed.mp ?_, hbox⟩; rintro ⟨x, y⟩ hp
  have hp_box := (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr hbox hp
  by_cases hy0 : y = 0; · subst hy0; exact Or.inl (hy0_mem x hp_box.1 hp)
  have hy_pos : 0 < y := lt_of_le_of_ne hp_box.2.1 (Ne.symm hy0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / y)
  let R : ℕ → Set (ℝ × ℝ) := fun n ↦ {q | q.1 ∈ Icc 0 (b n) ∧ (n : ℝ) * q.2 = q.1}
  have hR_cl : IsClosed (⋃ n ∈ Finset.Ico 1 N, R n) := isClosed_biUnion_finset fun _ _ ↦
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_eq (by fun_prop) continuous_fst)
  by_contra hnot; have hnot_fin : (x, y) ∉ ⋃ n ∈ Finset.Ico 1 N, R n := fun hmem ↦ hnot <|
    Or.inr <| by simp only [Finset.mem_Ico, mem_iUnion] at hmem ⊢
                 obtain ⟨n, ⟨hn1, -⟩, hRn⟩ := hmem; exact ⟨n, hn1, hRn⟩
  obtain ⟨⟨x', y'⟩, ⟨hy', hnotR⟩, hfan⟩ := mem_closure_iff.mp hp
    ({q | y / 2 < q.2} ∩ (⋃ n ∈ Finset.Ico 1 N, R n)ᶜ)
    ((isOpen_lt continuous_const continuous_snd).inter hR_cl.isOpen_compl)
    ⟨show y / 2 < y by linarith, hnot_fin⟩
  change y / 2 < y' at hy'; rcases hfan with hB | hR
  · have hy'0 := (hB₀ _ hB).2; dsimp at hy'0; linarith
  · simp only [mem_iUnion, exists_prop] at hR; obtain ⟨n, hn1, hx', hny⟩ := hR; dsimp at hx' hny
    have hx'1 : x' ≤ 1 := hx'.2.trans (hb n hn1)
    have hn_lt : (n : ℝ) < 2 / y := (lt_div_iff₀ hy_pos).mpr <| by
      have := mul_lt_mul_of_pos_left hy' (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)); linarith
    exact hnotR (mem_biUnion (Finset.mem_Ico.mpr ⟨hn1, Nat.cast_lt.mp (hn_lt.trans hN)⟩)
      ⟨hx', hny⟩)

/-! ### Section 1: Harmonic Fan -/
section HarmonicFan
/-- The harmonic fan subset of `ℝ × ℝ`, union of `[0, 1] × {0}` and rays `y = x / n` (`n ≥ 1`). -/
def harmonicFanSet : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0} ∪
  ⋃ (n : ℕ) (_ : 1 ≤ n), {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ (n : ℝ) * p.2 = p.1}
lemma harmonicFanSet_def : harmonicFanSet = {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0} ∪
    ⋃ (n : ℕ) (_ : 1 ≤ n), {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ (n : ℝ) * p.2 = p.1} := by rfl
@[simp, grind =] lemma mem_harmonicFanSet_iff {p : ℝ × ℝ} : p ∈ harmonicFanSet ↔
    (p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0) ∨
      ∃ n : ℕ, 1 ≤ n ∧ p.1 ∈ Icc (0 : ℝ) 1 ∧ (n : ℝ) * p.2 = p.1 := by
  rw [harmonicFanSet_def]; simp only [mem_union, mem_iUnion, exists_prop]; rfl
/-- The harmonic fan continuum as a topological subspace of `ℝ × ℝ`. -/
abbrev HarmonicFan : Type := ↥harmonicFanSet
/-- The vertex `(0, 0)` of `HarmonicFan`. -/
def harmonicFanVertex : HarmonicFan :=
  ⟨(0, 0), mem_harmonicFanSet_iff.mpr (Or.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)⟩
/-- The midpoint `(1 / 2, 0)` of the limit bar of `HarmonicFan`. -/
noncomputable def harmonicFanMidLimit : HarmonicFan :=
  ⟨(1 / 2, 0), mem_harmonicFanSet_iff.mpr (Or.inl ⟨⟨by norm_num, by norm_num⟩, rfl⟩)⟩
/-- The endpoint `(1, 0)` of the limit bar of `HarmonicFan`. -/
def harmonicFanEndLimit : HarmonicFan :=
  ⟨(1, 0), mem_harmonicFanSet_iff.mpr (Or.inl ⟨⟨zero_le_one, le_rfl⟩, rfl⟩)⟩
@[simp] lemma harmonicFanVertex_coe : (harmonicFanVertex : ℝ × ℝ) = (0, 0) := by rfl
@[simp] lemma harmonicFanMidLimit_coe : (harmonicFanMidLimit : ℝ × ℝ) = (1 / 2, 0) := by rfl
@[simp] lemma harmonicFanEndLimit_coe : (harmonicFanEndLimit : ℝ × ℝ) = (1, 0) := by rfl
private lemma hFanBox : IsClosed harmonicFanSet ∧ harmonicFanSet ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  rw [harmonicFanSet_def]
  exact isClosed_fanUnion (fun _ h ↦ h) (fun _ _ ↦ le_rfl) fun _ h _ ↦ ⟨h, rfl⟩
theorem isClosed_harmonicFanSet : IsClosed harmonicFanSet := hFanBox.1
theorem isCompact_harmonicFanSet : IsCompact harmonicFanSet :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_harmonicFanSet hFanBox.2
private noncomputable def posRays : Set (ℝ × ℝ) :=
  ⋃ m : ℕ, (fun t : ℝ ↦ (t, t / ((m + 1 : ℕ) : ℝ))) '' Ioc (0 : ℝ) 1
private lemma posRays_sub : posRays ⊆ harmonicFanSet := by
  rintro _ ⟨_, ⟨m, rfl⟩, t, ht, rfl⟩; exact mem_harmonicFanSet_iff.mpr
    (Or.inr ⟨m + 1, Nat.le_add_left 1 m, ⟨ht.1.le, ht.2⟩, mul_div_cancel₀ t (by positivity)⟩)
private lemma sub_closure_posRays : harmonicFanSet ⊆ closure posRays := by
  rintro ⟨x, y⟩ hxy; by_cases hy0 : y = 0
  · subst hy0; rw [Metric.mem_closure_iff]; intro ε hε; have hx := (hFanBox.2 hxy).1
    by_cases hx0 : x = 0
    · subst hx0; let t : ℝ := min (ε / 2) 1
      have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) zero_lt_one, min_le_right _ _⟩
      refine ⟨(t, t / ((0 + 1 : ℕ) : ℝ)), mem_iUnion.mpr ⟨0, t, ht, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp
      rw [zero_sub, abs_neg, abs_of_pos ht.1, Nat.cast_one, div_one, zero_sub, abs_neg,
        abs_of_pos ht.1, max_self]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε); have hN : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      refine ⟨(x, x / ((m + 1 : ℕ) : ℝ)), mem_iUnion.mpr ⟨m, x, ⟨hx_pos, hx.2⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp
      rw [sub_self, abs_zero, zero_sub, abs_neg, abs_of_pos (div_pos hx_pos hN)]
      have : 1 < ((m + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp (hm.trans (by push_cast; linarith))
      exact max_lt hε ((div_lt_iff₀ hN).mpr (by linarith [hx.2]))
  · rcases mem_harmonicFanSet_iff.mp hxy with ⟨-, h0⟩ | ⟨n, hn1, hx, hny⟩; · exact (hy0 h0).elim
    dsimp at hx hny; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (mul_left_cancel₀ hn0 (by linarith))
    exact subset_closure (mem_iUnion.mpr ⟨n - 1, x, ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩,
      Prod.ext rfl (by simp [Nat.sub_add_cancel hn1, ← hny, mul_div_cancel_left₀ y hn0])⟩)
theorem isConnected_harmonicFanSet : IsConnected harmonicFanSet := by
  let rays : Set (ℝ × ℝ) := ⋃ m : ℕ, (fun t : ℝ ↦ (t, t / ((m + 1 : ℕ) : ℝ))) '' Icc (0 : ℝ) 1
  have hr : IsConnected rays := ⟨⟨(0, 0), mem_iUnion.mpr ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩,
    isPreconnected_iUnion ⟨(0, 0), mem_iInter.mpr fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
      fun _ ↦ ((isConnected_Icc zero_le_one).image _ (by fun_prop)).2⟩
  have h1 : rays ⊆ harmonicFanSet := by
    rintro _ ⟨_, ⟨m, rfl⟩, t, ht, rfl⟩; exact mem_harmonicFanSet_iff.mpr
      (Or.inr ⟨m + 1, Nat.le_add_left 1 m, ht, mul_div_cancel₀ t (by positivity)⟩)
  exact hr.subset_closure h1 <| sub_closure_posRays.trans <|
    closure_mono (iUnion_mono fun _ ↦ image_mono Ioc_subset_Icc_self)
instance instCompactSpaceHarmonicFan : CompactSpace HarmonicFan :=
  isCompact_iff_compactSpace.mp isCompact_harmonicFanSet
instance instConnectedSpaceHarmonicFan : ConnectedSpace HarmonicFan :=
  isConnected_iff_connectedSpace.mp isConnected_harmonicFanSet
instance instNontrivialHarmonicFan : Nontrivial HarmonicFan := ⟨⟨harmonicFanVertex,
  harmonicFanMidLimit, fun h ↦ by
    have := congrArg (fun q : HarmonicFan ↦ q.1.1) h; norm_num at this⟩⟩
private lemma smul_mem_hFan {c : ℝ} (hc : 0 ≤ c) {p : ℝ × ℝ} (hp : p ∈ harmonicFanSet)
    (hx1 : c * p.1 ≤ 1) : (c * p.1, c * p.2) ∈ harmonicFanSet := by
  rcases mem_harmonicFanSet_iff.mp hp with ⟨hx, hy⟩ | ⟨k, hk, hx, hky⟩
  · exact mem_harmonicFanSet_iff.mpr
      (Or.inl ⟨⟨mul_nonneg hc hx.1, hx1⟩, by dsimp; rw [hy, mul_zero]⟩)
  · exact mem_harmonicFanSet_iff.mpr
      (Or.inr ⟨k, hk, ⟨mul_nonneg hc hx.1, hx1⟩, by dsimp at hky ⊢; linear_combination c * hky⟩)
/-- The complement `HarmonicFan \ {(1 / 2, 0)}` has connectivity degree `1`-$Qo$. -/
theorem isDegQo_compl_harmonicFanMidLimit :
    IsDegQo ↥({harmonicFanMidLimit}ᶜ : Set HarmonicFan) 1 := by
  rw [isDegQo_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl]
  refine ⟨{harmonicFanVertex}, singleton_nonempty _, finite_singleton _, singleton_subset_iff.mpr
    fun h ↦ by have := congrArg (fun q : HarmonicFan ↦ q.1.1) h; norm_num at this,
    (ncard_singleton _).le, fun U hUo ⟨q₀, hq₀U⟩ _ ↦ ?_⟩
  obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨_, ⟨hpW, hp_ray⟩⟩ := mem_closure_iff.mp (sub_closure_posRays q₀.2) W hWo hq₀U
  obtain ⟨m, x₀, hx₀, rfl⟩ := mem_iUnion.mp hp_ray; let n : ℕ := m + 1
  have hn1 : 1 ≤ n := Nat.le_add_left 1 m; have hn0 : (n : ℝ) ≠ 0 := by positivity
  let p₀ : HarmonicFan := ⟨(x₀, x₀ / (n : ℝ)), posRays_sub hp_ray⟩
  let sq : HarmonicFan → HarmonicFan := fun q ↦ ⟨((1 / 4) * q.1.1, (1 / 4) * q.1.2),
    smul_mem_hFan (by norm_num) q.2 (by linarith [(hFanBox.2 q.2).1.2])⟩
  let rf : Icc (0 : ℝ) 1 → HarmonicFan := fun t ↦ ⟨(t.1, t.1 / (n : ℝ)),
    mem_harmonicFanSet_iff.mpr (Or.inr ⟨n, hn1, t.2, mul_div_cancel₀ t.1 hn0⟩)⟩
  have hsq_c : Continuous sq := Continuous.subtype_mk (by fun_prop) _
  have hrf_c : Continuous rf := Continuous.subtype_mk (by fun_prop) _
  let D : Set HarmonicFan := range sq ∪ range rf
  have hv_CR : harmonicFanVertex ∈ range sq ∩ range rf := ⟨⟨harmonicFanVertex,
    Subtype.ext (by simp [sq])⟩, ⟨⟨0, le_rfl, zero_le_one⟩, Subtype.ext (by simp [rf])⟩⟩
  have hD_cont : IsContinuum D := ⟨⟨harmonicFanVertex, Or.inl hv_CR.1⟩,
    (isCompact_range hsq_c).union (isCompact_range hrf_c), ⟨harmonicFanVertex, Or.inl hv_CR.1⟩,
    (isConnected_range hsq_c).isPreconnected.union' ⟨_, hv_CR⟩
      (isConnected_range hrf_c).isPreconnected⟩
  have hD_sub : D ⊆ ({harmonicFanMidLimit}ᶜ : Set HarmonicFan) := by
    rintro _ (⟨q, rfl⟩ | ⟨t, rfl⟩) hmid
    · have := congrArg (fun z : HarmonicFan ↦ z.1.1) (mem_singleton_iff.mp hmid)
      dsimp [sq, harmonicFanMidLimit] at this; linarith [(hFanBox.2 q.2).1.2]
    · have hx := congrArg (fun z : HarmonicFan ↦ z.1.1) (mem_singleton_iff.mp hmid)
      have hy := congrArg (fun z : HarmonicFan ↦ z.1.2) (mem_singleton_iff.mp hmid)
      dsimp [rf, harmonicFanMidLimit] at hx hy; rw [hx] at hy
      exact div_ne_zero (by norm_num) hn0 hy
  have hv_int : harmonicFanVertex ∈ interior D := mem_interior.mpr
    ⟨{q : HarmonicFan | q.1.1 < 1 / 4}, fun ⟨⟨x, y⟩, hxy⟩ hq ↦ Or.inl ⟨⟨(4 * x, 4 * y),
      smul_mem_hFan (by norm_num) hxy (by change x < 1 / 4 at hq; dsimp; linarith)⟩,
      Subtype.ext (Prod.ext (by dsimp [sq]; ring) (by dsimp [sq]; ring))⟩,
      isOpen_lt (by fun_prop) continuous_const, show (0 : ℝ) < 1 / 4 by norm_num⟩
  have hp₀_int : p₀ ∈ interior D := mem_interior.mpr
    ⟨{q : HarmonicFan | |(n : ℝ) * q.1.2 - q.1.1| < q.1.2}, fun ⟨⟨x, y⟩, hxy⟩ hq ↦ Or.inr <| by
      change |(n : ℝ) * y - x| < y at hq
      have hy_pos : 0 < y := by linarith [abs_nonneg ((n : ℝ) * y - x)]
      rcases mem_harmonicFanSet_iff.mp hxy with ⟨-, hy0⟩ | ⟨r, _, hx, hry⟩
      · dsimp at hy0; linarith
      dsimp at hx hry; rw [← hry] at hq; obtain ⟨h1, h2⟩ := abs_lt.mp hq
      have := Nat.cast_lt (α := ℝ).mp (lt_of_mul_lt_mul_right
        (show (r : ℝ) * y < ((n + 1 : ℕ) : ℝ) * y by push_cast; linarith) hy_pos.le)
      have := Nat.cast_lt (α := ℝ).mp (lt_of_mul_lt_mul_right
        (show (n : ℝ) * y < ((r + 1 : ℕ) : ℝ) * y by push_cast; linarith) hy_pos.le)
      obtain rfl : n = r := by omega
      exact ⟨⟨x, hx⟩, Subtype.ext (Prod.ext rfl
        (show x / (n : ℝ) = y by rw [← hry, mul_div_cancel_left₀ y hn0]))⟩,
      isOpen_lt (by fun_prop) (by fun_prop), by
        change |(n : ℝ) * (x₀ / (n : ℝ)) - x₀| < x₀ / (n : ℝ)
        rw [mul_div_cancel₀ x₀ hn0, sub_self, abs_zero]; exact div_pos hx₀.1 (by positivity)⟩
  exact ⟨D, hD_cont, hD_sub, ⟨harmonicFanVertex, rfl, hv_int⟩, ⟨p₀, hp₀_int, hpW⟩⟩
theorem harmonicFanMidLimit_mem_nboHyperspace_one :
    ({harmonicFanMidLimit} : NonemptyCompacts HarmonicFan) ∈ nboHyperspace HarmonicFan 1 :=
  mem_nboHyperspace_iff.mpr (Or.inr isDegQo_compl_harmonicFanMidLimit)
/-- The complement `HarmonicFan \ {(1 / 2, 0)}` fails connectivity degree `1`-$Q3$. -/
theorem not_isDegQ3_compl_harmonicFanMidLimit :
    ¬ IsDegQ3 ↥({harmonicFanMidLimit}ᶜ : Set HarmonicFan) 1 := by
  rw [isDegQ3_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl]; rintro ⟨-, hQ3⟩
  have hend : harmonicFanEndLimit ∈ ({harmonicFanMidLimit}ᶜ : Set HarmonicFan) := fun h ↦ by
    have := congrArg (fun q : HarmonicFan ↦ q.1.1) (mem_singleton_iff.mp h); norm_num at this
  obtain ⟨B, -, hB_fin, -, hB_card, hend_B, hB⟩ := hQ3 harmonicFanEndLimit hend
  have hB_eq : B = {harmonicFanEndLimit} := (Set.eq_of_subset_of_ncard_le
    (singleton_subset_iff.mpr hend_B) (hB_card.trans (ncard_singleton _).symm.le) hB_fin).symm
  obtain ⟨D, hD, hD_sub, ⟨b, hbB, hbD⟩, ⟨u, huD, huU⟩⟩ := hB {q | q.1.1 < 1 / 4}
    (isOpen_lt (by fun_prop) continuous_const)
    ⟨harmonicFanVertex, show (0 : ℝ) < 1 / 4 by norm_num⟩
    fun q hq hmid ↦ by rw [mem_singleton_iff.mp hmid] at hq; norm_num [harmonicFanMidLimit] at hq
  rw [hB_eq, mem_singleton_iff] at hbB; subst hbB
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.isOpen_iff.mp hD.isClosed.isOpen_compl
    harmonicFanMidLimit (fun h ↦ hD_sub h rfl)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε₀); let K : ℝ := ((k + 1 : ℕ) : ℝ)
  have hK_pos : 0 < K := by positivity
  have hK_gt : 2 / ε₀ < K := hk.trans (by dsimp [K]; push_cast; linarith)
  let c : ℝ := 2 / (2 * K + 1); have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 / K := (div_lt_div_iff₀ (by positivity) hK_pos).mpr (by linarith)
  let φ : HarmonicFan → ℝ := fun q ↦ max (1 / 2 - q.1.1) (q.1.2 - c * q.1.1)
  have hφ_end : φ harmonicFanEndLimit < 0 :=
    max_lt (show (1 / 2 : ℝ) - 1 < 0 by norm_num) (show (0 : ℝ) - c * 1 < 0 by linarith)
  have hφ_u : 0 < φ u :=
    lt_of_lt_of_le (by change u.1.1 < 1 / 4 at huU; linarith) (le_max_left _ _)
  obtain ⟨⟨⟨x, y⟩, hxy⟩, hqD, hφ0⟩ : (0 : ℝ) ∈ φ '' D :=
    (hD.isPreconnected.image φ (by fun_prop : Continuous φ).continuousOn).ordConnected.out
      ⟨harmonicFanEndLimit, hbD, rfl⟩ ⟨u, huD, rfl⟩ ⟨hφ_end.le, hφ_u.le⟩
  change max (1 / 2 - x) (y - c * x) = 0 at hφ0
  have hx_ge : 1 / 2 ≤ x := by linarith [le_max_left (1 / 2 - x) (y - c * x)]
  have hy_le : y ≤ c * x := by linarith [le_max_right (1 / 2 - x) (y - c * x)]
  rcases max_choice (1 / 2 - x) (y - c * x) with hmax | hmax <;> rw [hmax] at hφ0
  · obtain rfl : x = 1 / 2 := by linarith
    have h1K : 1 / K < ε₀ / 2 := (div_lt_iff₀ hK_pos).mpr
      (by have := (div_lt_iff₀ hε₀_pos).mp hK_gt; linarith)
    refine hball ?_ hqD; rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
      Real.dist_eq]; dsimp [harmonicFanMidLimit]
    rw [sub_self, abs_zero, sub_zero, abs_of_nonneg (hFanBox.2 hxy).2.1]
    exact max_lt hε₀_pos (hy_le.trans_lt (by linarith))
  · obtain rfl : y = c * x := by linarith
    rcases mem_harmonicFanSet_iff.mp hxy with ⟨-, hc0⟩ | ⟨n, -, -, hnc⟩; · dsimp at hc0; nlinarith
    dsimp at hnc; have hden : 2 * K + 1 ≠ 0 := by positivity
    have hnc1 : (n : ℝ) * c = 1 :=
      mul_right_cancel₀ (by linarith : x ≠ 0) (by linear_combination hnc)
    dsimp [c] at hnc1; field_simp [hden] at hnc1; dsimp [K] at hnc1
    have := Nat.cast_injective (R := ℝ)
      (show ((2 * n : ℕ) : ℝ) = ((2 * (k + 1) + 1 : ℕ) : ℝ) by push_cast at hnc1 ⊢; linarith)
    omega
theorem harmonicFanMidLimit_notMem_nbHyperspace_one :
    ({harmonicFanMidLimit} : NonemptyCompacts HarmonicFan) ∉ nbHyperspace HarmonicFan 1 := by
  rw [mem_nbHyperspace_iff]; rintro (huniv | hQ3)
  · rw [NonemptyCompacts.coe_singleton] at huniv; have := congrArg (fun q : HarmonicFan ↦ q.1.1)
      (mem_singleton_iff.mp (huniv.symm ▸ mem_univ harmonicFanVertex)); norm_num at this
  · exact not_isDegQ3_compl_harmonicFanMidLimit hQ3
theorem harmonicFanMidLimit_notMem_ccHyperspace_one :
    ({harmonicFanMidLimit} : NonemptyCompacts HarmonicFan) ∉ ccHyperspace HarmonicFan 1 :=
  fun hcc ↦ harmonicFanMidLimit_notMem_nbHyperspace_one <| mem_nbHyperspace_iff.mpr <|
    (mem_ccHyperspace_iff.mp hcc).imp id fun hQ1 ↦ hQ1.isDegQ2.isDegQ3
end HarmonicFan

/-! ### Section 2: Shrinking Harmonic Fan $F_\omega$ -/
section ShrinkingFan
/-- The shrinking harmonic fan $F_\omega \subseteq \mathbb{R}^2$ of segments `[0, 1 / n]` along
slope `1 / n`. -/
def shrinkingFanSet : Set (ℝ × ℝ) :=
  {(0, 0)} ∪ ⋃ (n : ℕ) (_ : 1 ≤ n), {p | p.1 ∈ Icc (0 : ℝ) (1 / (n : ℝ)) ∧ (n : ℝ) * p.2 = p.1}
lemma shrinkingFanSet_def : shrinkingFanSet = {(0, 0)} ∪ ⋃ (n : ℕ) (_ : 1 ≤ n),
    {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) (1 / (n : ℝ)) ∧ (n : ℝ) * p.2 = p.1} := by rfl
@[simp, grind =] lemma mem_shrinkingFanSet_iff {p : ℝ × ℝ} : p ∈ shrinkingFanSet ↔ p = (0, 0) ∨
    ∃ n : ℕ, 1 ≤ n ∧ p.1 ∈ Icc (0 : ℝ) (1 / (n : ℝ)) ∧ (n : ℝ) * p.2 = p.1 := by
  rw [shrinkingFanSet_def]; simp only [mem_union, mem_singleton_iff, mem_iUnion, exists_prop]; rfl
/-- The shrinking harmonic fan continuum $F_\omega$ as a subspace of `ℝ × ℝ`. -/
abbrev ShrinkingFan : Type := ↥shrinkingFanSet
/-- The vertex `(0, 0)` of `ShrinkingFan`. -/
def shrinkingFanVertex : ShrinkingFan := ⟨(0, 0), mem_shrinkingFanSet_iff.mpr (Or.inl rfl)⟩
@[simp] lemma shrinkingFanVertex_coe : (shrinkingFanVertex : ℝ × ℝ) = (0, 0) := by rfl
private lemma sFan_sq_le {p : ℝ × ℝ} (hp : p ∈ shrinkingFanSet) : p.1 ^ 2 ≤ p.2 := by
  rcases mem_shrinkingFanSet_iff.mp hp with rfl | ⟨n, hn1, hx, hny⟩; · norm_num
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn1)
  have hnx : (n : ℝ) * p.1 ≤ 1 := by simpa [mul_comm] using (le_div_iff₀ hn_pos).mp hx.2
  nlinarith [mul_le_mul_of_nonneg_right hnx (show 0 ≤ p.2 by nlinarith [hx.1])]
private lemma sFanBox : IsClosed shrinkingFanSet ∧ shrinkingFanSet ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  have hpar : shrinkingFanSet ⊆ {p : ℝ × ℝ | p.1 ^ 2 ≤ p.2} := fun _ ↦ sFan_sq_le
  rw [shrinkingFanSet_def] at hpar ⊢; refine isClosed_fanUnion (fun _ hp ↦ ?_)
    (fun n hn1 ↦ div_le_one_of_le₀ (by exact_mod_cast hn1) (by positivity)) fun x _ hx0 ↦ ?_
  · rw [mem_singleton_iff.mp hp]; exact ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  · have hle := (isClosed_le (by fun_prop) continuous_snd).closure_subset_iff.mpr hpar hx0
    exact mem_singleton_iff.mpr (Prod.ext (by dsimp at hle; nlinarith [sq_nonneg x]) rfl)
theorem isClosed_shrinkingFanSet : IsClosed shrinkingFanSet := sFanBox.1
theorem isCompact_shrinkingFanSet : IsCompact shrinkingFanSet :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_shrinkingFanSet sFanBox.2
theorem isConnected_shrinkingFanSet : IsConnected shrinkingFanSet := by
  let ray : ℕ → Set (ℝ × ℝ) := fun m ↦
    let n : ℕ := m + 1; (fun t : ℝ ↦ (t, t / (n : ℝ))) '' Icc 0 (1 / (n : ℝ))
  have hEq : shrinkingFanSet = ⋃ m : ℕ, ray m := by
    ext ⟨x, y⟩; simp only [mem_shrinkingFanSet_iff, mem_iUnion, ray, mem_image]; refine ⟨?_, ?_⟩
    · rintro (h0 | ⟨n, hn1, hx, hny⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; exact ⟨0, 0, by norm_num, by simp⟩
      · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact ⟨n - 1, x, by simpa [Nat.sub_add_cancel hn1] using hx,
          Prod.ext rfl (by simp [Nat.sub_add_cancel hn1, ← hny, mul_div_cancel_left₀ y hn0])⟩
    · rintro ⟨m, t, ht, hpt⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpt
      exact Or.inr ⟨m + 1, Nat.le_add_left 1 m, ht, mul_div_cancel₀ t (by positivity)⟩
  rw [hEq]; exact ⟨⟨(0, 0), mem_iUnion.mpr ⟨0, 0, by norm_num, by simp⟩⟩, isPreconnected_iUnion
    ⟨(0, 0), mem_iInter.mpr fun _ ↦ ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩⟩ fun m ↦
      ((isConnected_Icc (by positivity : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ))).image _
        (by fun_prop)).2⟩
instance instCompactSpaceShrinkingFan : CompactSpace ShrinkingFan :=
  isCompact_iff_compactSpace.mp isCompact_shrinkingFanSet
instance instConnectedSpaceShrinkingFan : ConnectedSpace ShrinkingFan :=
  isConnected_iff_connectedSpace.mp isConnected_shrinkingFanSet
instance instNontrivialShrinkingFan : Nontrivial ShrinkingFan := ⟨⟨shrinkingFanVertex,
  ⟨(1, 1), mem_shrinkingFanSet_iff.mpr (Or.inr ⟨1, le_rfl, by norm_num, by norm_num⟩)⟩,
  fun h ↦ by have := congrArg (fun q : ShrinkingFan ↦ q.1.1) h; norm_num at this⟩⟩
/-- `ShrinkingFan` is semi-locally connected at its vertex `{(0, 0)}`. -/
theorem isSemiLocallyConnectedAt_shrinkingFanVertex :
    IsSemiLocallyConnectedAt ShrinkingFan {shrinkingFanVertex} := by
  rw [isSemiLocallyConnectedAt_iff]; intro U hUo hvU
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hUo shrinkingFanVertex (hvU rfl)
  let δ : ℝ := min (r / 2) (1 / 2); have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  let V : Set ShrinkingFan := {q | q.1.1 < δ}
  have hVU : V ⊆ U := fun q hq ↦ hball <| by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hbox := sFanBox.2 q.2; have hy_le : q.1.2 ≤ q.1.1 := by
      rcases mem_shrinkingFanSet_iff.mp q.2 with h0 | ⟨n, hn1, _, _⟩; · rw [h0]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith [hbox.2.1]
    dsimp [shrinkingFanVertex]
    rw [sub_zero, sub_zero, abs_of_nonneg hbox.1.1, abs_of_nonneg hbox.2.1]
    have hq_lt : q.1.1 < r := lt_of_lt_of_le hq ((min_le_left _ _).trans (by linarith))
    exact max_lt hq_lt (hy_le.trans_lt hq_lt)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ); let S : Set ℕ := {m | δ ≤ 1 / ((m + 1 : ℕ) : ℝ)}
  have hS_fin : S.Finite := (finite_Iio M).subset fun m hmδ ↦ Nat.lt_of_succ_lt <|
    Nat.cast_lt.mp <| ((le_div_iff₀ hδ_pos).mpr ((mul_comm ((m + 1 : ℕ) : ℝ) δ).trans_le
      ((le_div_iff₀ (by positivity)).mp hmδ))).trans_lt hM
  let seg : ℕ → Set ShrinkingFan := fun m ↦ range fun t : Icc δ (1 / ((m + 1 : ℕ) : ℝ)) ↦
    (⟨(t.1, t.1 / ((m + 1 : ℕ) : ℝ)), mem_shrinkingFanSet_iff.mpr <| Or.inr ⟨m + 1,
      Nat.le_add_left 1 m, ⟨hδ_pos.le.trans t.2.1, t.2.2⟩, mul_div_cancel₀ t.1 (by positivity)⟩⟩ :
      ShrinkingFan)
  have hVc_eq : (Vᶜ : Set ShrinkingFan) = ⋃ m ∈ S, seg m := by
    ext ⟨⟨x, y⟩, hxy⟩; simp only [V, S, seg, mem_compl_iff, mem_ofPred_eq, not_lt, mem_iUnion,
      exists_prop, mem_range]; refine ⟨fun hδ_le ↦ ?_, fun ⟨m, _, t, ht⟩ ↦ ?_⟩
    · rcases mem_shrinkingFanSet_iff.mp hxy with h0 | ⟨n, hn1, hx, hny⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0; change δ ≤ 0 at hδ_le; linarith
      · dsimp at hx hny; change δ ≤ x at hδ_le
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine ⟨n - 1, by simpa [Nat.sub_add_cancel hn1] using hδ_le.trans hx.2,
          ⟨x, hδ_le, by simpa [Nat.sub_add_cancel hn1] using hx.2⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        simp [Nat.sub_add_cancel hn1, ← hny, mul_div_cancel_left₀ y hn0]
    · have hx := congrArg (fun q : ShrinkingFan ↦ q.1.1) ht; dsimp at hx; exact hx ▸ t.2.1
  have hseg_conn : ∀ m ∈ S, IsConnected (seg m) := fun m hmδ ↦ by
    have : ConnectedSpace (Icc δ (1 / ((m + 1 : ℕ) : ℝ))) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc hmδ)
    exact isConnected_range (Continuous.subtype_mk (by fun_prop) _)
  have hlt_top : ENat.card (ConnectedComponents ↥(Vᶜ : Set ShrinkingFan)) < ⊤ :=
    (hVc_eq ▸ enatCard_connectedComponents_biUnion_le_of_finite hS_fin le_rfl hseg_conn).trans_lt
      (ENat.natCast_lt_top _)
  refine ⟨V, isOpen_lt (by fun_prop) continuous_const, singleton_subset_iff.mpr hδ_pos, hVU, ?_⟩
  by_contra hinf
  have : Infinite (ConnectedComponents ↥(Vᶜ : Set ShrinkingFan)) :=
    not_finite_iff_infinite.mp hinf
  exact hlt_top.ne ENat.card_eq_top_of_infinite
theorem shrinkingFanVertex_notMem_ncHyperspace (n : ℕ) :
    ({shrinkingFanVertex} : NonemptyCompacts ShrinkingFan) ∉ ncHyperspace ShrinkingFan n := by
  rw [mem_ncHyperspace_iff]
  have hy_ne : ∀ z : ↥({shrinkingFanVertex}ᶜ : Set ShrinkingFan), z.1.1.2 ≠ 0 := fun z hz0 ↦
    z.2 (Subtype.ext (show z.1.1 = (0, 0) from
      Prod.ext (by nlinarith [sFan_sq_le z.1.2, sq_nonneg z.1.1.1]) hz0))
  let invSlope : ↥({shrinkingFanVertex}ᶜ : Set ShrinkingFan) → ℝ := fun z ↦ z.1.1.1 / z.1.1.2
  have hcont : Continuous invSlope := Continuous.div (by fun_prop) (by fun_prop) hy_ne
  have hnat : ∀ z, ∃ r : ℕ, invSlope z = r := fun z ↦
    (mem_shrinkingFanSet_iff.mp z.1.2).elim (fun h0 ↦ (z.2 (Subtype.ext h0)).elim)
      fun ⟨r, _, _, hry⟩ ↦ ⟨r, (div_eq_iff (hy_ne z)).mpr hry.symm⟩
  let tip : ℕ → ↥({shrinkingFanVertex}ᶜ : Set ShrinkingFan) := fun k ↦
    let m : ℝ := ((k + 1 : ℕ) : ℝ); let t : ℝ := 1 / m
    ⟨⟨(t, t / m), mem_shrinkingFanSet_iff.mpr <| Or.inr ⟨k + 1, Nat.le_add_left 1 k,
      ⟨by positivity, le_rfl⟩, mul_div_cancel₀ t (by positivity)⟩⟩, fun h ↦
      (one_div_ne_zero (by positivity : m ≠ 0))
        (congrArg (fun q : ShrinkingFan ↦ q.1.1) (mem_singleton_iff.mp h))⟩
  have htip : ∀ k, invSlope (tip k) = ((k + 1 : ℕ) : ℝ) := fun _ ↦
    div_div_cancel₀ (one_div_ne_zero (by positivity))
  have hinj : Function.Injective fun k : ℕ ↦ ConnectedComponents.mk (tip k) := fun k₁ k₂ hEq ↦ by
    have hop : IsOpen {z | invSlope z = ((k₁ + 1 : ℕ) : ℝ)} := isOpen_iff_mem_nhds.mpr fun z hz ↦
      mem_nhds_iff.mpr ⟨{w | |invSlope w - ((k₁ + 1 : ℕ) : ℝ)| < 1}, fun w hw ↦ by
        obtain ⟨r, hr⟩ := hnat w; change |invSlope w - _| < 1 at hw
        change invSlope w = _; rw [hr] at hw ⊢; obtain ⟨h1, h2⟩ := abs_lt.mp hw
        have := Nat.cast_lt (α := ℝ).mp (show (k₁ : ℝ) < r by push_cast at h1; linarith)
        have := Nat.cast_lt (α := ℝ).mp
          (show (r : ℝ) < ((k₁ + 2 : ℕ) : ℝ) by push_cast at h2 ⊢; linarith)
        exact congrArg Nat.cast (by omega),
        isOpen_lt (by fun_prop) continuous_const, by simp [mem_ofPred_eq.mp hz]⟩
    have hk₂ := IsClopen.connectedComponent_subset ⟨isClosed_eq hcont continuous_const, hop⟩
      (htip k₁) (ConnectedComponents.coe_eq_coe'.mp hEq.symm)
    exact Nat.succ.inj (Nat.cast_injective (R := ℝ) (hk₂.symm.trans (htip k₂)))
  have : Infinite (ConnectedComponents ↥({shrinkingFanVertex}ᶜ : Set ShrinkingFan)) :=
    Infinite.of_injective _ hinj
  rw [ENat.card_eq_top_of_infinite]; simp
theorem shrinkingFanVertex_notMem_ccHyperspace (n : ℕ) :
    ({shrinkingFanVertex} : NonemptyCompacts ShrinkingFan) ∉ ccHyperspace ShrinkingFan n :=
  fun hcc ↦ shrinkingFanVertex_notMem_ncHyperspace n <| mem_ncHyperspace_iff_or_isDegQ7.mpr <|
    (mem_ccHyperspace_iff.mp hcc).imp id
      fun hQ1 ↦ hQ1.isDegQ2.isDegQ3.isDegQ4.isDegQ5.isDegQ6.isDegQ7
theorem shrinkingFanVertex_notMem_iUnion_ccHyperspace :
    ({shrinkingFanVertex} : NonemptyCompacts ShrinkingFan) ∉
      ⋃ (n : ℕ) (_ : 1 ≤ n), ccHyperspace ShrinkingFan n := by
  simp only [mem_iUnion, exists_prop, not_exists, not_and]
  exact fun n _ ↦ shrinkingFanVertex_notMem_ccHyperspace n
end ShrinkingFan

/-! ### Section 3: One-Sided and Two-Sided Topologist's Sine Curves (`\label{dosenos}`, L1034) -/
section SineCurves
/-- The one-sided topologist's sine curve subset of `ℝ × ℝ`. -/
def oneSidedSineSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)} ∪ {p | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1}
lemma oneSidedSineSet_def : oneSidedSineSet =
    {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)} ∪
      {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1} := by rfl
@[simp, grind =] lemma mem_oneSidedSineSet_iff {p : ℝ × ℝ} : p ∈ oneSidedSineSet ↔
    (p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)) ∨ (p.1 = 0 ∧ p.2 ∈ Icc (-1 : ℝ) 1) := by
  rw [oneSidedSineSet_def]; rfl
/-- The one-sided topologist's sine curve continuum as a subspace of `ℝ × ℝ`. -/
abbrev OneSidedSine : Type := ↥oneSidedSineSet
/-- The bottom endpoint `(0, -1)` of the limit bar of `OneSidedSine`. -/
def oneSidedSineBotLimit : OneSidedSine :=
  ⟨(0, -1), mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)⟩
/-- The right endpoint `(1, Real.sin 1)` of `OneSidedSine`. -/
noncomputable def oneSidedSineRightEnd : OneSidedSine :=
  ⟨(1, Real.sin 1), mem_oneSidedSineSet_iff.mpr (Or.inl ⟨⟨zero_lt_one, le_rfl⟩, by norm_num⟩)⟩
@[simp] lemma oneSidedSineBotLimit_coe : (oneSidedSineBotLimit : ℝ × ℝ) = (0, -1) := by rfl
@[simp] lemma oneSidedSineRightEnd_coe :
    (oneSidedSineRightEnd : ℝ × ℝ) = (1, Real.sin 1) := by rfl
private lemma sine_box : oneSidedSineSet ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rintro ⟨x, y⟩ h; rcases mem_oneSidedSineSet_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · dsimp at hx hy; exact ⟨⟨hx.1.le, hx.2⟩, hy ▸ Real.sin_mem_Icc _⟩
  · dsimp at hx hy; subst hx; exact ⟨⟨le_rfl, zero_le_one⟩, hy⟩
theorem isClosed_oneSidedSineSet : IsClosed oneSidedSineSet := by
  rw [← closure_subset_iff_isClosed]; rintro ⟨x, y⟩ hp
  have hbox := (isClosed_Icc.prod isClosed_Icc).closure_subset_iff.mpr sine_box hp
  by_cases hx0 : x = 0; · exact mem_oneSidedSineSet_iff.mpr (Or.inr ⟨hx0, hbox.2⟩)
  have hx_pos : 0 < x := lt_of_le_of_ne hbox.1.1 (Ne.symm hx0)
  refine mem_oneSidedSineSet_iff.mpr (Or.inl ⟨⟨hx_pos, hbox.1.2⟩, ?_⟩); dsimp; by_contra hne
  have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 - Real.sin (1 / q.1)) (x, y) :=
    continuousAt_snd.sub (Real.continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_fst hx0))
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := mem_nhds_iff.mp <| Filter.Eventually.and
    ((isOpen_lt continuous_const continuous_fst).mem_nhds hx_pos)
    (hcont.eventually_ne (sub_ne_zero.mpr hne))
  obtain ⟨⟨x', y'⟩, hU', hmem⟩ := mem_closure_iff.mp hp U hU_open hpU
  obtain ⟨hx'_pos, hdiff⟩ := hU_sub hU'
  rcases mem_oneSidedSineSet_iff.mp hmem with ⟨-, hy'⟩ | ⟨hx'0, -⟩
  · dsimp at hy' hdiff; exact hdiff (sub_eq_zero.mpr hy')
  · dsimp at hx'0 hx'_pos; linarith
theorem isCompact_oneSidedSineSet : IsCompact oneSidedSineSet :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_oneSidedSineSet sine_box
private lemma sine_sub_closure :
    oneSidedSineSet ⊆ closure {p : ℝ × ℝ | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)} := by
  rintro ⟨x, y⟩ h; rcases mem_oneSidedSineSet_iff.mp h with hgraph | ⟨hx0, hy⟩
  · exact subset_closure hgraph
  · dsimp at hx0 hy; subst hx0; rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let d : ℝ := Real.arcsin y + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hk_ge : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 k
    have hk_gt : 1 / ε < ((k + 1 : ℕ) : ℝ) := hk.trans (by push_cast; linarith)
    have hd_gt1 : 1 < d := by
      dsimp [d]; nlinarith [Real.neg_pi_div_two_le_arcsin y, Real.two_le_pi]
    have hd_eps : 1 / ε < d := by
      dsimp [d]; nlinarith [Real.neg_pi_div_two_le_arcsin y, Real.two_le_pi]
    have hd_pos : 0 < d := by linarith
    refine ⟨(1 / d, y), ⟨⟨by positivity, div_le_one_of_le₀ hd_gt1.le hd_pos.le⟩, ?_⟩, ?_⟩
    · dsimp; rw [one_div_one_div, Real.sin_add_nat_mul_two_pi, Real.sin_arcsin hy.1 hy.2]
    · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; dsimp
      rw [sub_self, abs_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact max_lt ((div_lt_iff₀ hd_pos).mpr (by have := (div_lt_iff₀ hε).mp hd_eps; linarith)) hε
theorem isConnected_oneSidedSineSet : IsConnected oneSidedSineSet := by
  let G : Set (ℝ × ℝ) := {p | p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 = Real.sin (1 / p.1)}
  have hG_eq : G = (fun t : ℝ ↦ (t, Real.sin (1 / t))) '' Ioc (0 : ℝ) 1 := by
    ext ⟨x, y⟩; simp only [G, mem_ofPred_eq, mem_image]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨x, hx, Prod.ext rfl hy.symm⟩,
      by rintro ⟨t, ht, hEq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨ht, rfl⟩⟩
  have hG_conn : IsConnected G := hG_eq ▸ (isConnected_Ioc zero_lt_one).image _
    (continuousOn_id.prodMk (Real.continuous_sin.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ ht ↦ ht.1.ne')))
  exact hG_conn.subset_closure subset_union_left sine_sub_closure
instance instCompactSpaceOneSidedSine : CompactSpace OneSidedSine :=
  isCompact_iff_compactSpace.mp isCompact_oneSidedSineSet
instance instConnectedSpaceOneSidedSine : ConnectedSpace OneSidedSine :=
  isConnected_iff_connectedSpace.mp isConnected_oneSidedSineSet
instance instNontrivialOneSidedSine : Nontrivial OneSidedSine := ⟨⟨oneSidedSineBotLimit,
  oneSidedSineRightEnd, fun h ↦ by
    have := congrArg (fun q : OneSidedSine ↦ q.1.1) h; norm_num at this⟩⟩
/-- `OneSidedSine` is irreducible between `(0, -1)` and `(1, Real.sin 1)`. -/
theorem isIrreducibleBetween_oneSidedSine :
    IsIrreducibleBetween OneSidedSine oneSidedSineBotLimit oneSidedSineRightEnd := by
  rw [isIrreducibleBetween_iff]; intro K hK hbot hright
  have hproj : IsPreconnected ((fun q : OneSidedSine ↦ q.1.1) '' K) :=
    hK.isPreconnected.image _ (continuous_fst.comp continuous_subtype_val).continuousOn
  have hG_sub : {q : OneSidedSine | 0 < q.1.1} ⊆ K := by
    rintro ⟨⟨x, y⟩, hxy⟩ hx_pos; dsimp at hx_pos
    obtain ⟨⟨⟨x', y'⟩, hxy'⟩, hqK, hxx'⟩ :=
      hproj.ordConnected.out ⟨oneSidedSineBotLimit, hbot, rfl⟩
        ⟨oneSidedSineRightEnd, hright, rfl⟩ ⟨hx_pos.le, (sine_box hxy).1.2⟩
    dsimp at hxx'; subst hxx'
    have hy := ((mem_oneSidedSineSet_iff.mp hxy).resolve_right fun h ↦ hx_pos.ne' h.1).2
    have hy' := ((mem_oneSidedSineSet_iff.mp hxy').resolve_right fun h ↦ hx_pos.ne' h.1).2
    rwa [show (⟨(x', y), hxy⟩ : OneSidedSine) = ⟨(x', y'), hxy'⟩ from
      Subtype.ext (Prod.ext rfl (hy.trans hy'.symm))]
  refine eq_univ_of_forall fun q ↦ hK.isClosed.closure_subset_iff.mpr hG_sub ?_
  rw [mem_closure_iff]; intro U hUo hqU; obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨⟨x, y⟩, hV, hG⟩ := mem_closure_iff.mp (sine_sub_closure q.2) V hVo hqU
  exact ⟨⟨(x, y), mem_oneSidedSineSet_iff.mpr (Or.inl hG)⟩, hV, hG.1.1⟩
theorem isIrreducibleContinuum_oneSidedSine : IsIrreducibleContinuum OneSidedSine :=
  isIrreducibleContinuum_iff.mpr ⟨_, _, isIrreducibleBetween_oneSidedSine⟩
private lemma dosenos_eq : dosenosSet = oneSidedSineSet ∪ (- ·) '' oneSidedSineSet := by
  ext ⟨x, y⟩; simp only [mem_dosenosSet_iff, mem_union, mem_oneSidedSineSet_iff, mem_image]
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨⟨hx1, hx2⟩, hx0⟩, hy⟩ | ⟨hx0, hy⟩)
    · rcases lt_or_gt_of_ne (mem_singleton_iff.not.mp hx0) with hx_neg | hx_pos
      · refine Or.inr ⟨(-x, Real.sin (1 / (-x))), Or.inl ⟨⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        ext <;> dsimp; · ring
        · rw [one_div, inv_neg, Real.sin_neg, neg_neg, ← one_div, hy]
      · exact Or.inl (Or.inl ⟨⟨hx_pos, hx2⟩, hy⟩)
    · exact Or.inl (Or.inr ⟨hx0, hy⟩)
  · rintro ((⟨⟨hx_pos, hx1⟩, hy⟩ | ⟨hx0, hy⟩) | ⟨⟨x', y'⟩, hmem, hEq⟩)
    · exact Or.inl ⟨⟨⟨by linarith, hx1⟩, hx_pos.ne'⟩, hy⟩
    · exact Or.inr ⟨hx0, hy⟩
    · have hx' : -x' = x := congrArg Prod.fst hEq; have hy' : -y' = y := congrArg Prod.snd hEq
      rcases hmem with ⟨⟨hx'_pos, hx'1⟩, hy'_sin⟩ | ⟨hx'0, hy'_Icc⟩
      · dsimp at hx'_pos hx'1 hy'_sin ⊢
        refine Or.inl ⟨⟨⟨by linarith, by linarith⟩, mem_singleton_iff.not.mpr (by linarith)⟩, ?_⟩
        rw [← hx', ← hy', hy'_sin, one_div, one_div, inv_neg, Real.sin_neg]
      · dsimp at hx'0 hy'_Icc ⊢
        exact Or.inr ⟨by linarith, ⟨by linarith [hy'_Icc.2], by linarith [hy'_Icc.1]⟩⟩
theorem isClosed_dosenosSet : IsClosed dosenosSet := dosenos_eq ▸
  isClosed_oneSidedSineSet.union ((Homeomorph.neg (ℝ × ℝ)).isClosedMap _ isClosed_oneSidedSineSet)
theorem isCompact_dosenosSet : IsCompact dosenosSet := dosenos_eq ▸
  isCompact_oneSidedSineSet.union (isCompact_oneSidedSineSet.image continuous_neg)
theorem isConnected_dosenosSet : IsConnected dosenosSet := by
  rw [dosenos_eq]; have h0 : ((0 : ℝ), (0 : ℝ)) ∈ oneSidedSineSet :=
    mem_oneSidedSineSet_iff.mpr (Or.inr ⟨rfl, by norm_num⟩)
  have hneg := isConnected_oneSidedSineSet.image (- ·) continuous_neg.continuousOn
  exact ⟨⟨(0, 0), Or.inl h0⟩, isConnected_oneSidedSineSet.isPreconnected.union'
    ⟨(0, 0), h0, ⟨(0, 0), h0, by simp⟩⟩ hneg.isPreconnected⟩
instance instCompactSpaceDosenosSet : CompactSpace ↥dosenosSet :=
  isCompact_iff_compactSpace.mp isCompact_dosenosSet
instance instConnectedSpaceDosenosSet : ConnectedSpace ↥dosenosSet :=
  isConnected_iff_connectedSpace.mp isConnected_dosenosSet
instance instNontrivialDosenosSet : Nontrivial ↥dosenosSet :=
  ⟨⟨⟨(0, -1), zero_neg_one_mem_dosenosSet⟩,
    ⟨(-1, Real.sin (-1)), neg_one_sin_neg_one_mem_dosenosSet⟩,
    fun h ↦ by have := congrArg (fun q : ↥dosenosSet ↦ q.1.1) h; norm_num at this⟩⟩
end SineCurves

/-! ### Section 4: Spiral Ray Compactification with `Circle` -/
section SpiralCircle
/-- Spiral ray `(1 + 1 / t) * exp (i * t)` in `ℂ` accumulating on `Circle` as `t → ∞`. -/
noncomputable def spiralRayMap (t : ℝ) : ℂ :=
  ((1 + 1 / t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
lemma spiralRayMap_def : spiralRayMap =
    fun t : ℝ ↦ ((1 + 1 / t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by rfl
@[simp, grind =] lemma spiralRayMap_apply (t : ℝ) :
    spiralRayMap t = ((1 + 1 / t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by rfl
theorem norm_spiralRayMap_of_pos {t : ℝ} (ht : 0 < t) : ‖spiralRayMap t‖ = 1 + 1 / t := by
  rw [spiralRayMap_apply, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (by positivity)]
theorem continuousOn_spiralRayMap_Ici : ContinuousOn spiralRayMap (Ici 1) := by
  rw [spiralRayMap_def]; refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_)
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  exact continuousOn_const.add
    (continuousOn_const.div continuousOn_id fun _ hx ↦ (lt_of_lt_of_le zero_lt_one hx).ne')
/-- `spiralRayMap` is injective on `[1, ∞)` since `‖spiralRayMap t‖ = 1 + 1 / t`. -/
theorem injective_spiralRayMap_on_Ici : Set.InjOn spiralRayMap (Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hEq; have hnorm : 1 + 1 / t₁ = 1 + 1 / t₂ := by
    rw [← norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one ht₁),
      ← norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one ht₂), hEq]
  exact inv_injective (by simpa [one_div] using add_left_cancel hnorm)
/-- The union in `ℂ` of the unit circle `Circle` and the spiral ray `spiralRayMap '' [1, ∞)`. -/
noncomputable def spiralCircleSet : Set ℂ :=
  Subtype.val '' (univ : Set Circle) ∪ spiralRayMap '' Ici (1 : ℝ)
lemma spiralCircleSet_def : spiralCircleSet =
    Subtype.val '' (univ : Set Circle) ∪ spiralRayMap '' Ici (1 : ℝ) := by rfl
private lemma image_val_univ_circle : Subtype.val '' (univ : Set Circle) = {z : ℂ | ‖z‖ = 1} := by
  ext z; exact ⟨by rintro ⟨w, -, rfl⟩; exact Circle.norm_coe w,
    fun hz ↦ ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, trivial, rfl⟩⟩
@[simp, grind =] lemma mem_spiralCircleSet_iff {z : ℂ} :
    z ∈ spiralCircleSet ↔ ‖z‖ = 1 ∨ ∃ t ≥ (1 : ℝ), spiralRayMap t = z := by
  rw [spiralCircleSet_def, image_val_univ_circle]; simp
/-- Compactification of `[1, ∞)` with remainder `Circle`, realized as a subspace of `ℂ`. -/
abbrev SpiralCircle : Type := ↥spiralCircleSet
/-- Canonical embedding of the remainder `Circle` into `SpiralCircle`. -/
noncomputable def spiralCircleRemainder : C(Circle, SpiralCircle) :=
  ⟨fun w ↦ ⟨w.1, mem_spiralCircleSet_iff.mpr (Or.inl (Circle.norm_coe w))⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
@[simp, grind =] lemma spiralCircleRemainder_coe (w : Circle) :
    (spiralCircleRemainder w : ℂ) = w := by rfl
theorem injective_spiralCircleRemainder : Function.Injective spiralCircleRemainder :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun q : SpiralCircle ↦ (q : ℂ)) h)
theorem range_spiralCircleRemainder :
    range spiralCircleRemainder = {z : SpiralCircle | ‖(z : ℂ)‖ = 1} := by
  ext ⟨z, hz⟩; rw [mem_range, mem_ofPred_eq]
  exact ⟨by rintro ⟨w, hEq⟩; simpa using congrArg (fun q : SpiralCircle ↦ ‖(q : ℂ)‖) hEq.symm,
    fun h1 ↦ ⟨⟨z, mem_sphere_zero_iff_norm.mpr h1⟩, Subtype.ext rfl⟩⟩
/-- Canonical parameterization `[1, ∞) → SpiralCircle` of the dense open ray. -/
noncomputable def spiralRay : C(Ici (1 : ℝ), SpiralCircle) :=
  ⟨fun t ↦ ⟨spiralRayMap t.1, mem_spiralCircleSet_iff.mpr (Or.inr ⟨t.1, t.2, rfl⟩)⟩,
    Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.mp continuousOn_spiralRayMap_Ici) _⟩
@[simp, grind =] lemma spiralRay_coe (t : Ici (1 : ℝ)) :
    (spiralRay t : ℂ) = spiralRayMap t.1 := by rfl
theorem injective_spiralRay : Function.Injective spiralRay := fun t₁ t₂ h ↦ Subtype.ext <|
  injective_spiralRayMap_on_Ici t₁.2 t₂.2 (congrArg (fun q : SpiralCircle ↦ (q : ℂ)) h)
theorem norm_coe_spiralCircle_mem_Icc (z : SpiralCircle) : 1 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 2 := by
  rcases mem_spiralCircleSet_iff.mp z.2 with h1 | ⟨t, ht, hEq⟩
  · rw [h1]; exact ⟨le_rfl, by norm_num⟩
  · have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [← hEq, norm_spiralRayMap_of_pos ht_pos]
    exact ⟨by linarith [show 0 ≤ 1 / t by positivity],
      by linarith [div_le_one_of_le₀ ht ht_pos.le]⟩
theorem range_spiralRay : range spiralRay = {z : SpiralCircle | 1 < ‖(z : ℂ)‖} := by
  ext z; rw [mem_range, mem_ofPred_eq]; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨t, rfl⟩; rw [spiralRay_coe, norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one t.2)]
    linarith [one_div_pos.mpr (lt_of_lt_of_le zero_lt_one t.2)]
  · rcases mem_spiralCircleSet_iff.mp z.2 with h1 | ⟨t, ht, hEq⟩; · linarith
    exact ⟨⟨t, ht⟩, Subtype.ext hEq⟩
theorem isOpen_range_spiralRay : IsOpen (range spiralRay) := by
  rw [range_spiralRay]
  exact isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
private noncomputable def spiralRayInvIci
    (z : ↥{z : SpiralCircle | 1 < ‖(z : ℂ)‖}) : Ici (1 : ℝ) :=
  ⟨1 / (‖(z.1 : ℂ)‖ - 1), mem_Ici.mpr <|
    (one_le_div (by linarith [show 1 < ‖(z.1 : ℂ)‖ from z.2])).mpr
      (by linarith [(norm_coe_spiralCircle_mem_Icc z.1).2])⟩
private lemma spiralRayInvIci_apply (t : Ici (1 : ℝ)) (ht : 1 < ‖(spiralRay t : ℂ)‖) :
    spiralRayInvIci ⟨spiralRay t, ht⟩ = t := Subtype.ext <| by
  dsimp [spiralRayInvIci]
  rw [spiralRay_coe, norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one t.2)]
  have ht0 : t.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one t.2).ne'; field_simp; ring
/-- Explicit homeomorphism from `[1, ∞)` onto the open ray `{z : SpiralCircle | 1 < ‖z‖}`. -/
noncomputable def spiralRayHomeomorph : Ici (1 : ℝ) ≃ₜ ↥{z : SpiralCircle | 1 < ‖(z : ℂ)‖} where
  toFun t := ⟨spiralRay t, by rw [← range_spiralRay]; exact mem_range_self t⟩
  invFun := spiralRayInvIci
  left_inv t := spiralRayInvIci_apply t _
  right_inv z := by
    obtain ⟨t, ht⟩ : z.1 ∈ range spiralRay := by rw [range_spiralRay]; exact z.2
    have hEq : spiralRayInvIci z = t := by
      rw [show z = ⟨spiralRay t, ht.symm ▸ z.2⟩ from Subtype.ext ht.symm]
      exact spiralRayInvIci_apply t _
    exact Subtype.ext (by dsimp; rw [hEq, ht])
  continuous_toFun := Continuous.subtype_mk spiralRay.continuous fun t ↦ by
    rw [← range_spiralRay]; exact mem_range_self t
  continuous_invFun := Continuous.subtype_mk (Continuous.div continuous_const
    ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const) fun z ↦ sub_ne_zero.mpr (ne_of_gt (show 1 < ‖(z.1 : ℂ)‖ from z.2))) _
@[simp, grind =] lemma spiralRayHomeomorph_apply_coe (t : Ici (1 : ℝ)) :
    (spiralRayHomeomorph t : SpiralCircle) = spiralRay t := by rfl
theorem isClosed_spiralCircleSet : IsClosed spiralCircleSet := by
  rw [← closure_subset_iff_isClosed]; intro z hz
  have hge1 : 1 ≤ ‖z‖ := (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
    (fun w hw ↦ (norm_coe_spiralCircle_mem_Icc ⟨w, hw⟩).1) hz
  rcases eq_or_lt_of_le hge1 with h1 | hgt1; · exact mem_spiralCircleSet_iff.mpr (Or.inl h1.symm)
  let r : ℝ := (1 + ‖z‖) / 2; have hr1 : 1 < r := by dsimp [r]; linarith
  let T : ℝ := max 1 (1 / (r - 1))
  have hsub : spiralCircleSet ∩ {w : ℂ | r < ‖w‖} ⊆ spiralRayMap '' Icc 1 T := by
    rintro w ⟨hw, hrw⟩; change r < ‖w‖ at hrw
    rcases mem_spiralCircleSet_iff.mp hw with hnorm1 | ⟨t, ht, rfl⟩; · linarith
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    rw [norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one ht)] at hrw
    have ht_le : t ≤ 1 / (r - 1) := (le_div_iff₀ (by linarith)).mpr <| by
      rw [mul_comm]; exact ((lt_div_iff₀ (lt_of_lt_of_le zero_lt_one ht)).mp (by linarith)).le
    exact ht_le.trans (le_max_right _ _)
  have hcl : IsClosed (spiralRayMap '' Icc 1 T) := (isCompact_Icc.image_of_continuousOn
    (continuousOn_spiralRayMap_Ici.mono Icc_subset_Ici_self)).isClosed
  obtain ⟨t, ht, rfl⟩ := hcl.closure_subset_iff.mpr hsub <| mem_closure_iff.mpr fun U hUo hzU ↦
    let ⟨w, ⟨hwU, hwr⟩, hwS⟩ := mem_closure_iff.mp hz (U ∩ {w | r < ‖w‖})
      (hUo.inter (isOpen_lt continuous_const continuous_norm))
      ⟨hzU, show r < ‖z‖ by dsimp [r]; linarith⟩
    ⟨w, hwU, hwS, hwr⟩
  exact mem_spiralCircleSet_iff.mpr (Or.inr ⟨t, ht.1, rfl⟩)
theorem isCompact_spiralCircleSet : IsCompact spiralCircleSet :=
  (ProperSpace.isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_spiralCircleSet
    fun z hz ↦ Metric.mem_closedBall.mpr <| by
      simpa using (norm_coe_spiralCircle_mem_Icc ⟨z, hz⟩).2
private lemma circle_sub_closure_ray {T : ℝ} (hT : 1 ≤ T) :
    {z : ℂ | ‖z‖ = 1} ⊆ closure (spiralRayMap '' Ici T) := by
  intro w hw; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hθ_coe : Complex.exp ((θ : ℂ) * Complex.I) = w := by
    simpa [Circle.coe_exp] using congrArg (Subtype.val : Circle → ℂ) hθ
  obtain ⟨k, hk⟩ := exists_nat_gt (max (T - θ) (1 / ε - θ))
  let t : ℝ := θ + (k : ℝ) * (2 * Real.pi)
  have hk_le : (k : ℝ) ≤ (k : ℝ) * (2 * Real.pi) :=
    le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith [Real.two_le_pi])
  have ht_ge_T : T ≤ t := by
    have : T - θ < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk; dsimp [t]; linarith
  have ht_gt_eps : 1 / ε < t := by
    have : 1 / ε - θ < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk; dsimp [t]; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (hT.trans ht_ge_T)
  have hexp : Complex.exp ((t : ℂ) * Complex.I) = w := by
    rw [show (t : ℂ) * Complex.I = (θ : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) by
      dsimp [t]; push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, hθ_coe]
  refine ⟨spiralRayMap t, ⟨t, ht_ge_T, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, spiralRayMap_apply, hexp,
    show ((1 + 1 / t : ℝ) : ℂ) * w - w = ((1 / t : ℝ) : ℂ) * w by push_cast; ring,
    norm_mul, Complex.norm_real, hw, mul_one, Real.norm_of_nonneg (by positivity)]
  exact (div_lt_iff₀ ht_pos).mpr (by have := (div_lt_iff₀ hε).mp ht_gt_eps; linarith)
theorem isConnected_spiralCircleSet : IsConnected spiralCircleSet := by
  refine (isConnected_Ici.image _ continuousOn_spiralRayMap_Ici).subset_closure
    (by rw [spiralCircleSet_def]; exact subset_union_right) ?_
  rw [spiralCircleSet_def, image_val_univ_circle]
  exact union_subset (circle_sub_closure_ray le_rfl) subset_closure
instance instCompactSpaceSpiralCircle : CompactSpace SpiralCircle :=
  isCompact_iff_compactSpace.mp isCompact_spiralCircleSet
instance instConnectedSpaceSpiralCircle : ConnectedSpace SpiralCircle :=
  isConnected_iff_connectedSpace.mp isConnected_spiralCircleSet
instance instNontrivialSpiralCircle : Nontrivial SpiralCircle :=
  ⟨⟨spiralCircleRemainder 1, spiralRay ⟨1, le_rfl⟩, fun h ↦ by
    have hnorm := congrArg (fun z : SpiralCircle ↦ ‖(z : ℂ)‖) h
    rw [spiralCircleRemainder_coe, spiralRay_coe, Circle.norm_coe,
      norm_spiralRayMap_of_pos zero_lt_one] at hnorm; norm_num at hnorm⟩⟩
/-- Every tail `spiralRay '' Ici t₀` accumulates along the entire circle remainder. -/
theorem circle_subset_closure_spiralRay_Ici (t₀ : Ici (1 : ℝ)) :
    {z : SpiralCircle | ‖(z : ℂ)‖ = 1} ⊆ closure (spiralRay '' Ici t₀) := by
  intro z hz; rw [mem_closure_iff]; intro U hUo hzU
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨_, ⟨hV, t, ht, rfl⟩⟩ := mem_closure_iff.mp (circle_sub_closure_ray t₀.2 hz) V hVo hzU
  exact ⟨spiralRay ⟨t, t₀.2.trans ht⟩, hV, ⟨t, t₀.2.trans ht⟩, ht, rfl⟩
/-- The open ray `spiralRay` is dense in `SpiralCircle`. -/
theorem denseRange_spiralRay : DenseRange spiralRay := by
  intro z; rcases mem_spiralCircleSet_iff.mp z.2 with h1 | ⟨t, ht, hEq⟩
  · have himg : spiralRay '' Ici ⟨1, le_rfl⟩ = range spiralRay := by
      ext w; simp only [mem_image, mem_Ici, mem_range]
      exact ⟨fun ⟨t, _, hw⟩ ↦ ⟨t, hw⟩, fun ⟨t, hw⟩ ↦ ⟨t, t.2, hw⟩⟩
    exact himg ▸ circle_subset_closure_spiralRay_Ici ⟨1, le_rfl⟩ h1
  · exact subset_closure ⟨⟨t, ht⟩, Subtype.ext hEq⟩
theorem dense_spiralRay_Ici : Dense (range spiralRay) := denseRange_spiralRay
/-- Any subcontinuum of `SpiralCircle` meeting `{z | ‖z‖ = 1}` and containing `spiralRay t₀`
contains the entire tail `spiralRay '' Ici t₀` and all of `{z | ‖z‖ = 1}`. -/
theorem spiralRay_Ici_and_circle_subset_of_isContinuum {K : Set SpiralCircle}
    (hK : IsContinuum K) (hcirc : (K ∩ {z : SpiralCircle | ‖(z : ℂ)‖ = 1}).Nonempty)
    (t₀ : Ici (1 : ℝ)) (ht₀ : spiralRay t₀ ∈ K) :
    spiralRay '' Ici t₀ ⊆ K ∧ {z : SpiralCircle | ‖(z : ℂ)‖ = 1} ⊆ K := by
  obtain ⟨w, hwK, hw1⟩ := hcirc
  have htail : spiralRay '' Ici t₀ ⊆ K := by
    rintro _ ⟨t, ht, rfl⟩
    have ht₀_pos : (0 : ℝ) < t₀.1 := lt_of_lt_of_le zero_lt_one t₀.2
    have ht_pos : (0 : ℝ) < t.1 := lt_of_lt_of_le ht₀_pos ht
    have hf_conn : IsPreconnected ((fun z : SpiralCircle ↦ ‖(z : ℂ)‖) '' K) :=
      hK.isPreconnected.image _ (continuous_norm.comp continuous_subtype_val).continuousOn
    obtain ⟨z, hzK, hzn⟩ := hf_conn.ordConnected.out ⟨w, hwK, hw1⟩
      ⟨spiralRay t₀, ht₀, norm_spiralRayMap_of_pos ht₀_pos⟩
      ⟨by linarith [show 0 ≤ 1 / t.1 by positivity],
        add_le_add_right (one_div_le_one_div_of_le ht₀_pos ht) 1⟩
    change ‖(z : ℂ)‖ = 1 + 1 / t.1 at hzn
    obtain ⟨s, rfl⟩ : z ∈ range spiralRay := by
      rw [range_spiralRay, mem_ofPred_eq, hzn]; linarith [one_div_pos.mpr ht_pos]
    rw [spiralRay_coe, norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one s.2)] at hzn
    obtain rfl : s = t :=
      Subtype.ext (inv_injective (by simpa [one_div] using add_left_cancel hzn))
    exact hzK
  exact ⟨htail, (circle_subset_closure_spiralRay_Ici t₀).trans
    (hK.isClosed.closure_subset_iff.mpr htail)⟩
/-- Any subcontinuum of `SpiralCircle` meeting both the circle remainder and the open ray contains
the entire circle remainder. -/
theorem circle_subset_of_isContinuum_spiralCircle {K : Set SpiralCircle} (hK : IsContinuum K)
    (hcirc : (K ∩ {z : SpiralCircle | ‖(z : ℂ)‖ = 1}).Nonempty)
    (hray : (K ∩ {z : SpiralCircle | 1 < ‖(z : ℂ)‖}).Nonempty) :
    {z : SpiralCircle | ‖(z : ℂ)‖ = 1} ⊆ K := by
  obtain ⟨z₀, hz₀K, hz₀_gt⟩ := hray; rw [← range_spiralRay] at hz₀_gt; obtain ⟨t₀, rfl⟩ := hz₀_gt
  exact (spiralRay_Ici_and_circle_subset_of_isContinuum hK hcirc t₀ hz₀K).2
end SpiralCircle
end Papers.arxiv_2403_15595
