module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude-Alain Faure, "Elementary real
   analysis without compactness argument", arXiv:2410.19376 (v2),
   https://arxiv.org/abs/2410.19376v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19376.KeyLemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Cousin, Dini, Heine–Borel, Bolzano–Weierstrass, and Cantor (`arXiv:2410.19376v2`)

This module formalizes the definitions of gauges, tagged partitions, and `δ`-fine partitions,
together with Cousin's theorem, Dini's theorem, the Heine–Borel theorem, the
Bolzano–Weierstrass theorem, and Cantor's intersection theorem from Claude-Alain Faure,
*Elementary real analysis without compactness argument* (`arXiv:2410.19376v2`), proved directly
via the First and Second key-lemmas.

## Main declarations

* `Papers.arxiv_2410_19376.IsGaugeOn`: Positivity predicate for a gauge `δ : ℝ → ℝ` on `[a, b]`.
* `Papers.arxiv_2410_19376.TaggedPartition`: Tagged partition `a = a₀ < a₁ < ⋯ < aₙ = b` with
  tags `xᵢ ∈ [aᵢ₋₁, aᵢ]`.
* `Papers.arxiv_2410_19376.TaggedPartition.IsDeltaFine`: `δ`-fineness condition
  `[aᵢ₋₁, aᵢ] ⊆ [xᵢ - δ(xᵢ), xᵢ + δ(xᵢ)]`.
* `Papers.arxiv_2410_19376.cousin_theorem`: Existence of a `δ`-fine tagged partition of `[a, b]`
  for every gauge `δ` on `[a, b]`.
* `Papers.arxiv_2410_19376.dini_theorem`: Uniform convergence of a decreasing sequence of
  upper semicontinuous functions on a closed subset `C ⊆ [a, b]` converging pointwise to `0`.
* `Papers.arxiv_2410_19376.heine_borel_theorem`: Existence of a finite subcover for any open
  cover of a closed subset `C ⊆ [a, b]`.
* `Papers.arxiv_2410_19376.bolzano_weierstrass_theorem`: Finiteness of a subset `F ⊆ [a, b]`
  with no accumulation points in `[a, b]`.
* `Papers.arxiv_2410_19376.cantor_intersection_theorem`: Emptiness of some `Cₙ` for a
  decreasing sequence `(Cₙ)` of closed subsets of `[a, b]` with empty intersection.

## Source correspondence

* Definition (gauge, tagged partition, `δ`-fine partition)
  (`main.tex`, lines 322–332): `IsGaugeOn`, `TaggedPartition`,
  `TaggedPartition.IsDeltaFine`.
* Cousin's theorem (`main.tex`, lines 338–357): `cousin_theorem`.
* Dini's theorem (`main.tex`, lines 369–394): `dini_theorem`.
* Heine–Borel theorem (`main.tex`, lines 400–420):
  `heine_borel_theorem`.
* Bolzano–Weierstrass theorem (`main.tex`, lines 426–443):
  `bolzano_weierstrass_theorem`.
* Cantor's intersection theorem (`main.tex`, lines 449–468):
  `cantor_intersection_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19376

/-- **Definition (1)** (`arXiv:2410.19376v2`, lines 322–323). A *gauge* on the interval `[a, b]`
is a strictly positive function `δ` on `[a, b]`. -/
def IsGaugeOn (δ : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Set.Icc a b, 0 < δ x

@[simp]
theorem isGaugeOn_iff (δ : ℝ → ℝ) (a b : ℝ) :
    IsGaugeOn δ a b ↔ ∀ x ∈ Set.Icc a b, 0 < δ x :=
  Iff.rfl

/-- **Definition (2)** (`arXiv:2410.19376v2`, lines 325–326). A *tagged partition* of `[a, b]`
consists of strictly increasing partition points `a = a₀ < a₁ < ⋯ < aₙ = b` together with tags
`xᵢ ∈ [aᵢ₋₁, aᵢ]` for `i = 1, …, n`. -/
@[ext]
structure TaggedPartition (a b : ℝ) where
  /-- Number of subintervals. -/
  n : ℕ
  /-- Strictly increasing partition points `a = pts 0 < pts 1 < ⋯ < pts n = b`. -/
  pts : Fin (n + 1) → ℝ
  /-- Tag point `tags i ∈ [pts i.castSucc, pts i.succ]` in each subinterval. -/
  tags : Fin n → ℝ
  /-- Left endpoint matches `a`. -/
  left_eq : pts 0 = a
  /-- Right endpoint matches `b`. -/
  right_eq : pts (Fin.last n) = b
  /-- Partition points are strictly increasing. -/
  strictMono_pts : StrictMono pts
  /-- Each tag belongs to its corresponding closed subinterval. -/
  tag_mem : ∀ i : Fin n, tags i ∈ Set.Icc (pts i.castSucc) (pts i.succ)

/-- **Definition (3)** (`arXiv:2410.19376v2`, lines 328–330). A tagged partition `P` of `[a, b]`
is *`δ`-fine* if `[aᵢ₋₁, aᵢ] ⊆ [xᵢ - δ(xᵢ), xᵢ + δ(xᵢ)]` for every subinterval `i`. -/
def TaggedPartition.IsDeltaFine {a b : ℝ} (P : TaggedPartition a b) (δ : ℝ → ℝ) : Prop :=
  ∀ i : Fin P.n,
    Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆
      Set.Icc (P.tags i - δ (P.tags i)) (P.tags i + δ (P.tags i))

@[simp]
theorem TaggedPartition.isDeltaFine_iff {a b : ℝ} (P : TaggedPartition a b) (δ : ℝ → ℝ) :
    P.IsDeltaFine δ ↔ ∀ i : Fin P.n,
      Set.Icc (P.pts i.castSucc) (P.pts i.succ) ⊆
        Set.Icc (P.tags i - δ (P.tags i)) (P.tags i + δ (P.tags i)) :=
  Iff.rfl

/-- Single-interval tagged partition of `[x, s]` (`x < s`) with tag `t ∈ [x, s]`. -/
def TaggedPartition.single {x s : ℝ} (hxs : x < s) (t : ℝ) (ht : t ∈ Set.Icc x s) :
    TaggedPartition x s where
  n := 1
  pts i := if i = 0 then x else s
  tags _ := t
  left_eq := rfl
  right_eq := rfl
  strictMono_pts i j hij := by
    have hij' : i.val < j.val := hij
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩
    all_goals dsimp at hi hj hij'; first | omega | simpa using hxs
  tag_mem i := by
    rcases i with ⟨_ | i, hi⟩
    · exact ht
    · exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim

private def appendPts {a s t : ℝ} (P₁ : TaggedPartition a s) (P₂ : TaggedPartition s t)
    (i : Fin (P₁.n + P₂.n + 1)) : ℝ :=
  if h : i.val ≤ P₁.n then P₁.pts ⟨i.val, Nat.lt_succ_of_le h⟩
  else P₂.pts ⟨i.val - P₁.n, by omega⟩

private def appendTags {a s t : ℝ} (P₁ : TaggedPartition a s) (P₂ : TaggedPartition s t)
    (i : Fin (P₁.n + P₂.n)) : ℝ :=
  if h : i.val < P₁.n then P₁.tags ⟨i.val, h⟩
  else P₂.tags ⟨i.val - P₁.n, by omega⟩

/-- Concatenation `P₁ ∪ P₂` of a tagged partition `P₁` of `[a, s]` and a tagged partition `P₂`
of `[s, t]` into a tagged partition of `[a, t]` (`arXiv:2410.19376v2`, line 350). -/
def TaggedPartition.append {a s t : ℝ} (P₁ : TaggedPartition a s) (P₂ : TaggedPartition s t) :
    TaggedPartition a t where
  n := P₁.n + P₂.n
  pts := appendPts P₁ P₂
  tags := appendTags P₁ P₂
  left_eq := by
    simp [appendPts, P₁.left_eq]
  right_eq := by
    dsimp only [appendPts]
    by_cases hn₂ : P₂.n = 0
    · have hle : (Fin.last (P₁.n + P₂.n)).val ≤ P₁.n := by simp [hn₂]
      simp only [hle, ↓reduceDIte]
      have hlast : (⟨(Fin.last (P₁.n + P₂.n)).val, Nat.lt_succ_of_le hle⟩ : Fin (P₁.n + 1)) =
          Fin.last P₁.n := by
        ext; simp [hn₂]
      have h0 : (0 : Fin (P₂.n + 1)) = Fin.last P₂.n := by
        ext; simp [hn₂]
      rw [hlast, P₁.right_eq, ← P₂.left_eq, h0, P₂.right_eq]
    · have hnot : ¬ (Fin.last (P₁.n + P₂.n)).val ≤ P₁.n := by simp; omega
      simp only [hnot, ↓reduceDIte]
      have hlast : (⟨(Fin.last (P₁.n + P₂.n)).val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
          Fin.last P₂.n := by
        ext; simp
      rw [hlast, P₂.right_eq]
  strictMono_pts i j hij := by
    dsimp only [appendPts]
    by_cases hj : j.val ≤ P₁.n
    · have hi : i.val ≤ P₁.n := le_trans (le_of_lt hij) hj
      simp only [hi, hj, ↓reduceDIte]
      exact P₁.strictMono_pts hij
    · simp only [hj, ↓reduceDIte]
      by_cases hi : i.val ≤ P₁.n
      · simp only [hi, ↓reduceDIte]
        have h1 : P₁.pts ⟨i.val, Nat.lt_succ_of_le hi⟩ ≤ P₁.pts (Fin.last P₁.n) :=
          P₁.strictMono_pts.monotone (Fin.le_last _)
        have h2 : P₂.pts 0 < P₂.pts ⟨j.val - P₁.n, by omega⟩ :=
          P₂.strictMono_pts (by simp [Fin.lt_def]; omega)
        rw [P₁.right_eq] at h1
        rw [P₂.left_eq] at h2
        exact lt_of_le_of_lt h1 h2
      · simp only [hi, ↓reduceDIte]
        exact P₂.strictMono_pts (by simp [Fin.lt_def]; omega)
  tag_mem i := by
    dsimp only [appendPts, appendTags]
    by_cases hi : i.val < P₁.n
    · have hcs : i.castSucc.val ≤ P₁.n := Nat.le_of_lt hi
      have hsc : i.succ.val ≤ P₁.n := hi
      simp only [hi, hcs, hsc, ↓reduceDIte]
      exact P₁.tag_mem ⟨i.val, hi⟩
    · have hnot_sc : ¬ i.succ.val ≤ P₁.n := by simp; omega
      simp only [hi, hnot_sc, ↓reduceDIte]
      by_cases heq : i.val = P₁.n
      · have hcs : i.castSucc.val ≤ P₁.n := by simp [heq]
        simp only [hcs, ↓reduceDIte]
        have hlast :
            (⟨i.castSucc.val, Nat.lt_succ_of_le hcs⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n := by
          ext; simp [heq]
        have h0 : (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc = 0 := by
          ext; simp [heq]
        have h1 : (⟨i.succ.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
            (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ := by
          ext; simp [heq]
        rw [hlast, P₁.right_eq]
        have hm := P₂.tag_mem ⟨i.val - P₁.n, by omega⟩
        rwa [h0, ← h1, P₂.left_eq] at hm
      · have hnot_cs : ¬ i.castSucc.val ≤ P₁.n := by simp; omega
        simp only [hnot_cs, ↓reduceDIte]
        have hcs : (⟨i.castSucc.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
            (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc := by
          ext; simp
        have hsc : (⟨i.succ.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
            (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ := by
          ext; simp; omega
        rw [hcs, hsc]
        exact P₂.tag_mem ⟨i.val - P₁.n, by omega⟩

private lemma TaggedPartition.isDeltaFine_append {a s t : ℝ} {δ : ℝ → ℝ}
    {P₁ : TaggedPartition a s} {P₂ : TaggedPartition s t}
    (h₁ : P₁.IsDeltaFine δ) (h₂ : P₂.IsDeltaFine δ) :
    (P₁.append P₂).IsDeltaFine δ := by
  intro (i : Fin (P₁.n + P₂.n))
  dsimp only [TaggedPartition.append, appendPts, appendTags]
  by_cases hi : i.val < P₁.n
  · have hcs : i.castSucc.val ≤ P₁.n := Nat.le_of_lt hi
    have hsc : i.succ.val ≤ P₁.n := hi
    simp only [hi, hcs, hsc, ↓reduceDIte]
    exact h₁ ⟨i.val, hi⟩
  · have hnot_sc : ¬ i.succ.val ≤ P₁.n := by simp; omega
    simp only [hi, hnot_sc, ↓reduceDIte]
    by_cases heq : i.val = P₁.n
    · have hcs : i.castSucc.val ≤ P₁.n := by simp [heq]
      simp only [hcs, ↓reduceDIte]
      have hlast :
          (⟨i.castSucc.val, Nat.lt_succ_of_le hcs⟩ : Fin (P₁.n + 1)) = Fin.last P₁.n := by
        ext; simp [heq]
      have h0 : (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc = 0 := by
        ext; simp [heq]
      have h1 : (⟨i.succ.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
          (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ := by
        ext; simp [heq]
      rw [hlast, P₁.right_eq]
      have hm := h₂ ⟨i.val - P₁.n, by omega⟩
      rwa [h0, ← h1, P₂.left_eq] at hm
    · have hnot_cs : ¬ i.castSucc.val ≤ P₁.n := by simp; omega
      simp only [hnot_cs, ↓reduceDIte]
      have hcs : (⟨i.castSucc.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
          (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).castSucc := by
        ext; simp
      have hsc : (⟨i.succ.val - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
          (⟨i.val - P₁.n, by omega⟩ : Fin P₂.n).succ := by
        ext; simp; omega
      rw [hcs, hsc]
      exact h₂ ⟨i.val - P₁.n, by omega⟩

private lemma TaggedPartition.single_isDeltaFine {x s t : ℝ} (hxs : x < s) (ht : t ∈ Set.Icc x s)
    {δ : ℝ → ℝ} (hx_left : t - δ t ≤ x) (hs_right : s ≤ t + δ t) :
    (TaggedPartition.single hxs t ht).IsDeltaFine δ := by
  intro i
  rcases i with ⟨_ | i, hi⟩
  · intro y hy
    dsimp only [TaggedPartition.single, Fin.castSucc, Fin.succ] at hy ⊢
    simp only [Fin.mk_zero, zero_add] at hy ⊢
    exact ⟨le_trans hx_left hy.1, le_trans hy.2 hs_right⟩
  · exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi)).elim

/-- **Cousin's theorem** (`arXiv:2410.19376v2`, lines 338–357). For every gauge `δ` on `[a, b]`
(`a < b`), there exists a `δ`-fine tagged partition of `[a, b]`. -/
theorem cousin_theorem {a b : ℝ} (hab : a < b) {δ : ℝ → ℝ} (hδ : IsGaugeOn δ a b) :
    ∃ P : TaggedPartition a b, P.IsDeltaFine δ := by
  let ℐ : Set (Set ℝ) :=
    {I | ∃ u v, I = Set.Icc u v ∧ u < v ∧ ∃ P : TaggedPartition u v, P.IsDeltaFine δ}
  have h_all : Set.Icc a b ∈ ℐ := by
    refine first_key_lemma hab ℐ (fun s t has hst _ h1 h2 ↦ ?_) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · obtain ⟨u₁, v₁, huv₁, _, P₁, hP₁⟩ := h1
      obtain ⟨u₂, v₂, huv₂, _, P₂, hP₂⟩ := h2
      rcases (Set.Icc_eq_Icc_iff has.le).mp huv₁ with ⟨rfl, rfl⟩
      rcases (Set.Icc_eq_Icc_iff hst.le).mp huv₂ with ⟨rfl, rfl⟩
      exact ⟨a, t, rfl, lt_trans has hst, P₁.append P₂,
        TaggedPartition.isDeltaFine_append hP₁ hP₂⟩
    · have hδs : 0 < δ s := hδ s ⟨le_of_lt hs.1, hs.2⟩
      refine ⟨max a (s - δ s), ⟨le_max_left a _, max_lt hs.1 (by linarith)⟩, fun x hx ↦ ?_⟩
      refine ⟨x, s, rfl, hx.2, TaggedPartition.single hx.2 s ⟨le_of_lt hx.2, le_rfl⟩,
        TaggedPartition.single_isDeltaFine hx.2 ⟨le_of_lt hx.2, le_rfl⟩ ?_ (by linarith)⟩
      exact le_trans (le_max_right a _) hx.1
    · have hδs : 0 < δ s := hδ s ⟨hs.1, le_of_lt hs.2⟩
      refine ⟨min b (s + δ s), ⟨lt_min hs.2 (by linarith), min_le_left b _⟩, ?_⟩
      have hst : s < min b (s + δ s) := lt_min hs.2 (by linarith)
      exact ⟨s, min b (s + δ s), rfl, hst, TaggedPartition.single hst s ⟨le_rfl, le_of_lt hst⟩,
        TaggedPartition.single_isDeltaFine hst ⟨le_rfl, le_of_lt hst⟩ (by linarith)
          (min_le_right b _)⟩
  obtain ⟨u, v, huv, _, P, hP⟩ := h_all
  rcases (Set.Icc_eq_Icc_iff hab.le).mp huv with ⟨rfl, rfl⟩
  exact ⟨P, hP⟩

/-- **Dini's theorem** (`arXiv:2410.19376v2`, lines 369–394). Let `(fₙ)` be a decreasing sequence
of upper semicontinuous functions on a closed subset `C ⊆ [a, b]` converging pointwise to `0`
on `C`. Then `(fₙ)` converges uniformly to `0` on `C`. -/
theorem dini_theorem {a b : ℝ} {C : Set ℝ} (hC_sub : C ⊆ Set.Icc a b)
    (hC_closed : IsClosed C) {f : ℕ → ℝ → ℝ}
    (hf_usc : ∀ n, UpperSemicontinuousOn (f n) C)
    (hf_anti : ∀ x ∈ C, Antitone (f · x))
    (hf_tendsto : ∀ x ∈ C, Filter.Tendsto (f · x) Filter.atTop (nhds 0)) :
    TendstoUniformlyOn f 0 Filter.atTop C := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · filter_upwards with _ _ hx using hx.elim
  · have hab : a ≤ b := le_trans (hC_sub hx₀).1 (hC_sub hx₀).2
    have h_nonneg : ∀ n, ∀ x ∈ C, 0 ≤ f n x := by
      intro n x hxC
      refine le_of_tendsto (hf_tendsto x hxC) ?_
      filter_upwards [Filter.eventually_ge_atTop n] with m hmn
      exact hf_anti x hxC hmn
    let ℐ : Set (Set ℝ) := {I | ∃ n : ℕ, ∀ x ∈ I ∩ C, 0 ≤ f n x ∧ f n x < ε}
    have h_all : Set.Icc a b ∈ ℐ := by
      refine second_key_lemma hab ℐ (fun r s t _ hrs _ _ h1 h2 ↦ ?_) (fun s _ ↦ ?_)
      · obtain ⟨m, hm⟩ := h1
        obtain ⟨n, hn⟩ := h2
        refine ⟨max m n, fun x hx ↦ ⟨h_nonneg (max m n) x hx.2, ?_⟩⟩
        rcases le_or_gt x s with hxs | hsx
        · exact lt_of_le_of_lt (hf_anti x hx.2 (le_max_left m n)) (hm x ⟨⟨hx.1.1, hxs⟩, hx.2⟩).2
        · exact lt_of_le_of_lt (hf_anti x hx.2 (le_max_right m n))
            (hn x ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hx.2⟩).2
      · by_cases hsC : s ∈ C
        · obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
            ((hf_tendsto s hsC).eventually (Iio_mem_nhds hε))
          have hns : f n s < ε := hn n le_rfl
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.nhdsWithin_basis_ball.eventually_iff.mp (hf_usc n s hsC ε hns)
          refine ⟨δ / 2, half_pos hδ, n, fun x hx ↦ ⟨h_nonneg n x hx.2, hball ⟨?_, hx.2⟩⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
        · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl s hsC
          refine ⟨δ / 2, half_pos hδ, 0, fun x hx ↦ ?_⟩
          exfalso
          refine hball ?_ hx.2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
    obtain ⟨N, hN⟩ := h_all
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x hxC ↦ ?_⟩
    have hx_mem : x ∈ Set.Icc a b ∩ C := ⟨hC_sub hxC, hxC⟩
    have h0 : 0 ≤ f n x := h_nonneg n x hxC
    have hlt : f n x < ε := lt_of_le_of_lt (hf_anti x hxC hn) (hN x hx_mem).2
    rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg h0]
    exact hlt

/-- **Heine–Borel theorem** (`arXiv:2410.19376v2`, lines 400–420). Every open cover `𝒪` of a
closed subset `C ⊆ [a, b]` admits a finite subcover. -/
theorem heine_borel_theorem {a b : ℝ} {C : Set ℝ} (hC_sub : C ⊆ Set.Icc a b)
    (hC_closed : IsClosed C) {𝒪 : Set (Set ℝ)}
    (h𝒪_open : ∀ O ∈ 𝒪, IsOpen O) (h𝒪_cover : C ⊆ ⋃ O ∈ 𝒪, O) :
    ∃ ℱ : Finset (Set ℝ), (↑ℱ : Set (Set ℝ)) ⊆ 𝒪 ∧ C ⊆ ⋃ O ∈ ℱ, O := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, by simp, by simp⟩
  · have hab : a ≤ b := le_trans (hC_sub hx₀).1 (hC_sub hx₀).2
    let ℐ : Set (Set ℝ) :=
      {I | ∃ ℱ : Finset (Set ℝ), (↑ℱ : Set (Set ℝ)) ⊆ 𝒪 ∧ I ∩ C ⊆ ⋃ O ∈ ℱ, O}
    have h_all : Set.Icc a b ∈ ℐ := by
      refine second_key_lemma hab ℐ (fun r s t _ hrs _ _ h1 h2 ↦ ?_) (fun s _ ↦ ?_)
      · obtain ⟨ℱ₁, hℱ₁_sub, hℱ₁_cov⟩ := h1
        obtain ⟨ℱ₂, hℱ₂_sub, hℱ₂_cov⟩ := h2
        refine ⟨ℱ₁ ∪ ℱ₂, ?_, fun x hx ↦ ?_⟩
        · rw [Finset.coe_union]
          exact Set.union_subset hℱ₁_sub hℱ₂_sub
        · rcases le_or_gt x s with hxs | hsx
          · have hx₁ := hℱ₁_cov ⟨⟨hx.1.1, hxs⟩, hx.2⟩
            rw [Set.mem_iUnion₂] at hx₁ ⊢
            obtain ⟨O, hO, hxO⟩ := hx₁
            exact ⟨O, Finset.mem_union_left _ hO, hxO⟩
          · have hx₂ := hℱ₂_cov ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hx.2⟩
            rw [Set.mem_iUnion₂] at hx₂ ⊢
            obtain ⟨O, hO, hxO⟩ := hx₂
            exact ⟨O, Finset.mem_union_right _ hO, hxO⟩
      · by_cases hsC : s ∈ C
        · obtain ⟨O, hO𝒪, hsO⟩ := Set.mem_iUnion₂.mp (h𝒪_cover hsC)
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (h𝒪_open O hO𝒪) s hsO
          refine ⟨δ / 2, half_pos hδ, {O}, by simpa using hO𝒪, fun x hx ↦ ?_⟩
          simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
        · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hC_closed.isOpen_compl s hsC
          refine ⟨δ / 2, half_pos hδ, ∅, by simp, fun x hx ↦ ?_⟩
          exfalso
          refine hball ?_ hx.2
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
    obtain ⟨ℱ, hℱ_sub, hℱ_cov⟩ := h_all
    refine ⟨ℱ, hℱ_sub, fun x hxC ↦ hℱ_cov ⟨hC_sub hxC, hxC⟩⟩

/-- **Bolzano–Weierstrass theorem** (`arXiv:2410.19376v2`, lines 426–443). Every subset
`F ⊆ [a, b]` with no accumulation point in `[a, b]` is finite. -/
theorem bolzano_weierstrass_theorem {a b : ℝ} {F : Set ℝ} (hF_sub : F ⊆ Set.Icc a b)
    (hF_no_acc : ∀ s ∈ Set.Icc a b, ¬AccPt s (Filter.principal F)) :
    F.Finite := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Set.finite_empty
  · have hab : a ≤ b := le_trans (hF_sub hx₀).1 (hF_sub hx₀).2
    let ℐ : Set (Set ℝ) := {I | (I ∩ F).Finite}
    have h_all : Set.Icc a b ∈ ℐ := by
      refine second_key_lemma hab ℐ (fun r s t _ hrs _ _ h1 h2 ↦ ?_) (fun s hs ↦ ?_)
      · have hsub : Set.Icc a t ∩ F ⊆ (Set.Icc a s ∩ F) ∪ (Set.Icc r t ∩ F) := by
          intro x hx
          rcases le_or_gt x s with hxs | hsx
          · exact Or.inl ⟨⟨hx.1.1, hxs⟩, hx.2⟩
          · exact Or.inr ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hx.2⟩
        exact (h1.union h2).subset hsub
      · have hnot := hF_no_acc s hs
        rw [accPt_iff_nhds, not_forall] at hnot
        obtain ⟨U, hU⟩ := hnot
        rw [not_imp] at hU
        obtain ⟨hU_nhds, hU_no⟩ := hU
        push Not at hU_no
        obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_nhds
        refine ⟨δ / 2, half_pos hδ, (Set.finite_singleton s).subset fun x hx ↦ ?_⟩
        rw [Set.mem_singleton_iff]
        by_contra hxs
        have hx_ball : x ∈ Metric.ball s δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
        exact hxs (hU_no x ⟨hball hx_ball, hx.2⟩)
    have heq : Set.Icc a b ∩ F = F := Set.inter_eq_right.mpr hF_sub
    rwa [← heq]

/-- **Cantor's intersection theorem** (`arXiv:2410.19376v2`, lines 449–468). Let `(Cₙ)` be a
decreasing sequence of closed subsets of `[a, b]` whose intersection `⋂ n, Cₙ` is empty. Then
there exists `n : ℕ` with `Cₙ = ∅`. -/
theorem cantor_intersection_theorem {a b : ℝ} {C : ℕ → Set ℝ}
    (hC_sub : ∀ n, C n ⊆ Set.Icc a b) (hC_closed : ∀ n, IsClosed (C n))
    (hC_anti : Antitone C) (hC_empty : (⋂ n, C n) = ∅) :
    ∃ n, C n = ∅ := by
  by_cases h0 : C 0 = ∅
  · exact ⟨0, h0⟩
  · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr h0
    have hab : a ≤ b := le_trans (hC_sub 0 hx₀).1 (hC_sub 0 hx₀).2
    let ℐ : Set (Set ℝ) := {I | ∃ n : ℕ, I ∩ C n = ∅}
    have h_all : Set.Icc a b ∈ ℐ := by
      refine second_key_lemma hab ℐ (fun r s t _ hrs _ _ h1 h2 ↦ ?_) (fun s _ ↦ ?_)
      · obtain ⟨m, hm⟩ := h1
        obtain ⟨n, hn⟩ := h2
        refine ⟨max m n, Set.eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
        rcases le_or_gt x s with hxs | hsx
        · have hx_m : x ∈ Set.Icc a s ∩ C m :=
            ⟨⟨hx.1.1, hxs⟩, hC_anti (le_max_left m n) hx.2⟩
          rw [hm] at hx_m
          exact hx_m
        · have hx_n : x ∈ Set.Icc r t ∩ C n :=
            ⟨⟨le_of_lt (lt_trans hrs hsx), hx.1.2⟩, hC_anti (le_max_right m n) hx.2⟩
          rw [hn] at hx_n
          exact hx_n
      · have hs_not_mem : s ∉ (⋂ n, C n) := by simp [hC_empty]
        rw [Set.mem_iInter, not_forall] at hs_not_mem
        obtain ⟨n, hsn⟩ := hs_not_mem
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hC_closed n).isOpen_compl s hsn
        refine ⟨δ / 2, half_pos hδ, n, Set.eq_empty_of_forall_notMem fun x hx ↦ ?_⟩
        refine hball ?_ hx.2
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
    obtain ⟨n, hn⟩ := h_all
    refine ⟨n, ?_⟩
    rwa [Set.inter_eq_right.mpr (hC_sub n)] at hn

end Papers.arxiv_2410_19376
