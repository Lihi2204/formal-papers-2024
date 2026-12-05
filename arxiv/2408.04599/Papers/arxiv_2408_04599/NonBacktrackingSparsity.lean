module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import Papers.arxiv_2408_04599.Defs
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Non-Backtracking Walk Entropy and Subcubic High-Girth Local Edge Sparsity

This module establishes the Alon–Hoory–Linial non-backtracking walk entropy lower bound specialized
to graphs of degree in `{2, 3}`, together with the resulting local edge sparsity bound for subcubic
graphs of large girth:

1. `Papers.arxiv_2408_04599.card_ge_two_pow_of_girth_of_dense`: any finite simple
   graph `H` with minimum degree at least `2`, maximum degree at most `3`, girth strictly exceeding
   `2 * r` (`1 ≤ r`), and `|E(H)| > (6 / 5) |V(H)|` satisfies `|V(H)| ≥ 2 ^ ((r - 1) / 5)`.
2. `Papers.arxiv_2408_04599.card_induced_edges_le_of_girth_cubic`: in any finite
   graph `G` of maximum degree at most `3` and girth strictly exceeding `2 * r` (`1 ≤ r`), every
   vertex subset `U` with `|U| < 2 ^ ((r - 1) / 5)` induces at most `(6 / 5) |U|` edges.

## Main declarations

- `Papers.arxiv_2408_04599.IsNBWalkSeq`
- `Papers.arxiv_2408_04599.card_ge_two_pow_of_girth_of_dense`
- `Papers.arxiv_2408_04599.card_induced_edges_le_of_girth_cubic`

## Source correspondence

- Supports the asymptotic counterexample to Lemma `\label{l: assumption to vtx expanson}` in
  `main.tex` (`arXiv:2408.04599`) by certifying `(P2)` inside the
  high-girth cubic host graph.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

section NonBacktrackingSparsity

/-- Predicate that a vertex sequence `Fin (k + 1) → W` is a non-backtracking walk of length `k`
in `H` (each consecutive pair is adjacent, and no vertex repeats two steps apart). -/
def IsNBWalkSeq {W : Type*} (H : SimpleGraph W) {k : ℕ} (w : Fin (k + 1) → W) : Prop :=
  (∀ i : Fin k, H.Adj (w i.castSucc) (w i.succ)) ∧
    ∀ i : ℕ, (hi : i + 2 ≤ k) →
      w ⟨i, by omega⟩ ≠ w ⟨i + 2, by omega⟩

/-- Unfolding characterization of `IsNBWalkSeq`. -/
@[simp, grind =]
theorem isNBWalkSeq_iff {W : Type*} (H : SimpleGraph W) {k : ℕ} (w : Fin (k + 1) → W) :
    IsNBWalkSeq H w ↔
      (∀ i : Fin k, H.Adj (w i.castSucc) (w i.succ)) ∧
        ∀ i : ℕ, (hi : i + 2 ≤ k) → w ⟨i, by omega⟩ ≠ w ⟨i + 2, by omega⟩ :=
  Iff.rfl

private def nbSeqToWalk {W : Type*} {H : SimpleGraph W} :
    ∀ {k : ℕ} (w : Fin (k + 1) → W),
      (∀ i : Fin k, H.Adj (w i.castSucc) (w i.succ)) → H.Walk (w 0) (w (Fin.last k))
  | 0, _, _ => .nil
  | k + 1, w, hadj =>
    Walk.cons (hadj 0)
      (nbSeqToWalk (fun i ↦ w i.succ) fun i ↦ by
        simpa only [Fin.succ_castSucc] using hadj i.succ)

private lemma nbSeqToWalk_length {W : Type*} {H : SimpleGraph W} :
    ∀ {k : ℕ} (w : Fin (k + 1) → W) (hadj : ∀ i : Fin k, H.Adj (w i.castSucc) (w i.succ)),
      (nbSeqToWalk w hadj).length = k
  | 0, _, _ => rfl
  | k + 1, w, hadj => by
    change (Walk.cons (hadj 0) _).length = k + 1
    rw [Walk.length_cons, nbSeqToWalk_length]

private lemma nbSeqToWalk_getVert {W : Type*} {H : SimpleGraph W} :
    ∀ {k : ℕ} (w : Fin (k + 1) → W) (hadj : ∀ i : Fin k, H.Adj (w i.castSucc) (w i.succ))
      (i : ℕ) (hi : i ≤ k), (nbSeqToWalk w hadj).getVert i = w ⟨i, Nat.lt_succ_of_le hi⟩
  | 0, w, _, 0, _ => rfl
  | _ + 1, w, _, 0, _ => rfl
  | k + 1, w, hadj, i + 1, hi => by
    change (Walk.cons (hadj 0) _).getVert (i + 1) = w ⟨i + 1, Nat.lt_succ_of_le hi⟩
    rw [Walk.getVert_cons _ _ (Nat.succ_ne_zero i), Nat.succ_sub_one]
    exact nbSeqToWalk_getVert (fun j ↦ w j.succ) _ i (Nat.le_of_succ_le_succ hi)

private lemma walk_isPath_of_no_backtrack_of_girth {W : Type*} {H : SimpleGraph W} {r : ℕ}
    (hgirth : ∀ u : W, ∀ c : H.Walk u u, c.IsCycle → 2 * r < c.length) :
    ∀ {u v : W} (p : H.Walk u v), p.length ≤ r →
      (∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)) → p.IsPath
  | _, _, .nil, _, _ => Walk.IsPath.nil
  | u, _, .cons (v := w) hadj q, hlen, hnb => by
    classical
    have hq_path : q.IsPath := walk_isPath_of_no_backtrack_of_girth hgirth q
      (by simp only [Walk.length_cons] at hlen; omega)
      (fun i hi ↦ by
        have h1 := hnb (i + 1) (by simp only [Walk.length_cons]; omega)
        rwa [Walk.getVert_cons _ _ (Nat.succ_ne_zero i),
          Walk.getVert_cons _ _ (Nat.succ_ne_zero (i + 2)),
          Nat.succ_sub_one, Nat.succ_sub_one] at h1)
    refine (Walk.cons_isPath_iff hadj q).mpr ⟨hq_path, fun huq ↦ ?_⟩
    let q' := q.takeUntil u huq
    have hq'_path : q'.IsPath := hq_path.takeUntil huq
    have hq'_len_le : q'.length ≤ q.length := q.length_takeUntil_le_length huq
    have hq'_ne_one : q'.length ≠ 1 := by
      intro h1
      have hget : q.getVert 1 = u := by
        calc q.getVert 1 = q'.getVert 1 :=
              (Walk.getVert_takeUntil huq (by omega : 1 ≤ q'.length)).symm
          _ = q'.getVert q'.length := by rw [h1]
          _ = u := Walk.getVert_length q'
      have hnb0 : (Walk.cons hadj q).getVert 0 ≠ (Walk.cons hadj q).getVert 2 :=
        hnb 0 (by simp only [Walk.length_cons]; omega)
      rw [Walk.getVert_zero, Walk.getVert_cons _ _ (by decide : (2 : ℕ) ≠ 0)] at hnb0
      exact hnb0 hget.symm
    have hnot_edge : s(u, w) ∉ q'.edges := fun he ↦
      hq'_ne_one (hq'_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he))
    have hcyc : (Walk.cons hadj q').IsCycle := Path.cons_isCycle ⟨q', hq'_path⟩ hadj hnot_edge
    have hgt := hgirth u (Walk.cons hadj q') hcyc
    simp only [Walk.length_cons] at hlen hgt
    omega

private lemma nbSeq_inj_of_girth {W : Type*} {H : SimpleGraph W} {r : ℕ}
    (hgirth : ∀ u : W, ∀ c : H.Walk u u, c.IsCycle → 2 * r < c.length)
    {w₁ w₂ : Fin (r + 1) → W} (hw₁ : IsNBWalkSeq H w₁) (hw₂ : IsNBWalkSeq H w₂)
    (h0 : w₁ 0 = w₂ 0) (hlast : w₁ (Fin.last r) = w₂ (Fin.last r)) : w₁ = w₂ := by
  let p₁ : H.Walk (w₁ 0) (w₁ (Fin.last r)) := nbSeqToWalk w₁ hw₁.1
  let p₂ : H.Walk (w₁ 0) (w₁ (Fin.last r)) :=
    (nbSeqToWalk w₂ hw₂.1).copy h0.symm hlast.symm
  have hp₁_path : p₁.IsPath := walk_isPath_of_no_backtrack_of_girth hgirth p₁
    (by simp [p₁, nbSeqToWalk_length]) fun i hi ↦ by
      rw [nbSeqToWalk_length] at hi
      rw [nbSeqToWalk_getVert w₁ hw₁.1 i (by omega),
        nbSeqToWalk_getVert w₁ hw₁.1 (i + 2) (by omega)]
      exact hw₁.2 i hi
  have hp₂_path : p₂.IsPath := by
    rw [Walk.isPath_copy]
    exact walk_isPath_of_no_backtrack_of_girth hgirth (nbSeqToWalk w₂ hw₂.1)
      (by simp [nbSeqToWalk_length]) fun i hi ↦ by
        rw [nbSeqToWalk_length] at hi
        rw [nbSeqToWalk_getVert w₂ hw₂.1 i (by omega),
          nbSeqToWalk_getVert w₂ hw₂.1 (i + 2) (by omega)]
        exact hw₂.2 i hi
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    obtain ⟨_, _, _, c, hcyc, hclen⟩ := hp₁_path.exists_isCycle_length_le_add_of_ne hp₂_path hne
    have hlen₁ : p₁.length = r := nbSeqToWalk_length w₁ hw₁.1
    have hlen₂ : p₂.length = r := by simp [p₂, nbSeqToWalk_length]
    have hgt := hgirth _ c hcyc
    omega
  ext ⟨i, hi⟩
  have hget := congr_arg (fun p ↦ Walk.getVert p i) hp_eq
  have hi_le : i ≤ r := Nat.lt_succ_iff.mp hi
  have h1 : p₁.getVert i = w₁ ⟨i, hi⟩ := nbSeqToWalk_getVert w₁ hw₁.1 i hi_le
  have h2 : p₂.getVert i = w₂ ⟨i, hi⟩ := by
    dsimp only [p₂]
    rw [Walk.getVert_copy]
    exact nbSeqToWalk_getVert w₂ hw₂.1 i hi_le
  rw [← h1, ← h2, hget]

private abbrev NBWalk {W : Type*} (H : SimpleGraph W) (k : ℕ) : Type _ :=
  {w : Fin (k + 1) → W // IsNBWalkSeq H w}

private abbrev NBStart {W : Type*} (H : SimpleGraph W) (k : ℕ) (a b : W) : Type _ :=
  {w : NBWalk H k // w.1 0 = a ∧ w.1 ⟨min 1 k, by omega⟩ = b}

private abbrev NBDart {W : Type*} (H : SimpleGraph W) : Type _ :=
  {d : W × W // H.Adj d.1 d.2}

private noncomputable def nbWeightProd {W : Type*} (H : SimpleGraph W) [H.LocallyFinite]
    (k : ℕ) (w : Fin (k + 1) → W) : ℝ :=
  ∏ i ∈ Finset.Ico 1 k, ((H.degree (w ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩) : ℝ) - 1)

private lemma nbWeightProd_pos {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    (hmin : ∀ w : W, 2 ≤ H.degree w) (k : ℕ) (w : Fin (k + 1) → W) :
    0 < nbWeightProd H k w := by
  refine Finset.prod_pos fun i _ ↦ ?_
  have h2 : (2 : ℝ) ≤ H.degree (w ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩) := by
    exact_mod_cast hmin (w ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩)
  linarith

private lemma nbWeightProd_succ_eq {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    {k : ℕ} (hk : 1 ≤ k) (w : Fin (k + 2) → W) :
    nbWeightProd H (k + 1) w =
      ((H.degree (w 1) : ℝ) - 1) * nbWeightProd H k (fun i ↦ w i.succ) := by
  classical
  have hsplit : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [nbWeightProd, hsplit, Finset.prod_insert (by simp)]
  congr 1
  refine Finset.prod_bij (fun i _ ↦ i - 1) (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
    (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
    (fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  exact congrArg (fun x ↦ (H.degree (w x) : ℝ) - 1)
    (Fin.ext (by
      simp [Nat.mod_eq_of_lt (by omega : i < k + 2),
        Nat.mod_eq_of_lt (by omega : i - 1 < k + 1)]
      omega))

private lemma nbWeightProd_split {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    {r j : ℕ} (hj1 : 1 ≤ j) (hjr : j < r) (w : Fin (r + 1) → W) :
    nbWeightProd H r w =
      nbWeightProd H j (fun i : Fin (j + 1) ↦ w ⟨j - i.1, by omega⟩) *
        nbWeightProd H (r - j + 1) (fun i : Fin (r - j + 2) ↦ w ⟨(j - 1) + i.1, by omega⟩) := by
  classical
  have hIco : Finset.Ico 1 r = Finset.Ico 1 j ∪ Finset.Ico j r := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 j) (Finset.Ico j r) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
  rw [nbWeightProd, hIco, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun i _ ↦ j - i) (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        exact ⟨j - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact congrArg (fun x ↦ (H.degree (w x) : ℝ) - 1)
      (Fin.ext (by
        simp [Nat.mod_eq_of_lt (by omega : j - i < j + 1),
          Nat.mod_eq_of_lt (by omega : i < r + 1)]
        omega))
  · refine Finset.prod_bij (fun i _ ↦ i - (j - 1))
      (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
      (fun a ha b hb hab ↦ by rw [Finset.mem_Ico] at ha hb; omega)
      (fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        exact ⟨(j - 1) + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    exact congrArg (fun x ↦ (H.degree (w x) : ℝ) - 1)
      (Fin.ext (by
        simp [Nat.mod_eq_of_lt (by omega : i - (j - 1) < r - j + 2),
          Nat.mod_eq_of_lt (by omega : i < r + 1)]
        omega))

private lemma nbWeightProd_eq_two_pow {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]
    (hmin : ∀ w : W, 2 ≤ H.degree w) (hmax : ∀ w : W, H.degree w ≤ 3)
    (k : ℕ) (w : Fin (k + 1) → W) :
    nbWeightProd H k w =
      (2 : ℝ) ^ (∑ i ∈ Finset.Ico 1 k,
        ((H.degree (w ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩) : ℝ) - 2)) := by
  classical
  rw [nbWeightProd, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set v := w ⟨i % (k + 1), Nat.mod_lt i (Nat.succ_pos k)⟩
  have h2 : 2 ≤ H.degree v := hmin v
  have h3 : H.degree v ≤ 3 := hmax v
  rcases Nat.eq_or_lt_of_le h2 with hdeg2 | hgt2
  · rw [← hdeg2]; norm_num
  · have hdeg3 : H.degree v = 3 := by omega
    rw [hdeg3]; norm_num

private noncomputable def nbExtSum {W : Type*} [Fintype W]
    (H : SimpleGraph W) [H.LocallyFinite] (k : ℕ) (a b : W) : ℝ := by
  classical exact ∑ w : NBStart H k a b, 1 / nbWeightProd H k w.1.1

private lemma nbExtSum_one {W : Type*} [Fintype W] (H : SimpleGraph W) [H.LocallyFinite]
    {a b : W} (hab : H.Adj a b) : nbExtSum H 1 a b = 1 := by
  classical
  let w₀ : Fin 2 → W := ![a, b]
  have hw₀_nb : IsNBWalkSeq H w₀ :=
    ⟨fun i ↦ by fin_cases i; exact hab, fun i hi ↦ by omega⟩
  let s₀ : NBStart H 1 a b := ⟨⟨w₀, hw₀_nb⟩, rfl, rfl⟩
  have huniq : ∀ s : NBStart H 1 a b, s = s₀ := fun s ↦ by
    rcases s with ⟨⟨w, hw⟩, ha, hb⟩
    ext i; fin_cases i
    · exact ha
    · exact hb
  rw [nbExtSum, Fintype.sum_eq_single s₀ fun s hs ↦ absurd (huniq s) hs]
  simp [s₀, nbWeightProd]

private lemma nbStart_heq {W : Type*} {H : SimpleGraph W} {k : ℕ} {a b₁ b₂ : W}
    (hb : b₁ = b₂) (s₁ : NBStart H k a b₁) (s₂ : NBStart H k a b₂)
    (hfn : s₁.1.1 = s₂.1.1) : HEq s₁ s₂ := by
  subst hb
  exact heq_of_eq (Subtype.ext (Subtype.ext hfn))

private def nbStartSuccEquiv {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) [H.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) {a b : W} (hab : H.Adj a b) :
    NBStart H (k + 1) a b ≃
      Σ c : {c : W // c ∈ (H.neighborFinset b).erase a}, NBStart H k b c.1 where
  toFun s :=
    let c : W := s.1.1 ⟨2, by omega⟩
    have hc_adj : H.Adj b c := by
      have h1 := s.1.2.1 ⟨1, by omega⟩
      have hb' : s.1.1 ⟨1, by omega⟩ = b := by
        simpa [Nat.min_eq_left (by omega : 1 ≤ k + 1)] using s.2.2
      have h0 : (⟨1, by omega⟩ : Fin (k + 1)).castSucc = (⟨1, by omega⟩ : Fin (k + 2)) := rfl
      have h1s : (⟨1, by omega⟩ : Fin (k + 1)).succ = (⟨2, by omega⟩ : Fin (k + 2)) := rfl
      rw [h0, h1s, hb'] at h1
      exact h1
    have hc_ne : c ≠ a := by
      have hnb := s.1.2.2 0 (by omega)
      have ha' : s.1.1 0 = a := s.2.1
      exact fun heq ↦ hnb (ha'.trans heq.symm)
    have hc_mem : c ∈ (H.neighborFinset b).erase a :=
      Finset.mem_erase.mpr ⟨hc_ne, (H.mem_neighborFinset b c).mpr hc_adj⟩
    let u : Fin (k + 1) → W := fun i ↦ s.1.1 i.succ
    have hu_nb : IsNBWalkSeq H u :=
      ⟨fun i ↦ by
        have hstep := s.1.2.1 i.succ
        rw [← Fin.succ_castSucc] at hstep
        exact hstep,
        fun i hi ↦ by
          change s.1.1 ⟨i + 1, by omega⟩ ≠ s.1.1 ⟨i + 1 + 2, by omega⟩
          exact s.1.2.2 (i + 1) (by omega)⟩
    have hu0 : u 0 = b := by
      simpa [u, Nat.min_eq_left (by omega : 1 ≤ k + 1)] using s.2.2
    have hu1 : u ⟨min 1 k, by omega⟩ = c := by
      simp only [u, Nat.min_eq_left hk, c]
      rfl
    ⟨⟨c, hc_mem⟩, ⟨⟨u, hu_nb⟩, hu0, hu1⟩⟩
  invFun p :=
    let c := p.1.1
    let u := p.2.1.1
    have hc_ne : c ≠ a := (Finset.mem_erase.mp p.1.2).1
    let w : Fin (k + 2) → W := Fin.cons a u
    have hw_adj : ∀ i : Fin (k + 1), H.Adj (w i.castSucc) (w i.succ) := fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [w, Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one]
        change H.Adj a (u 0)
        rw [show u 0 = b from p.2.2.1]
        exact hab
      · change H.Adj (u j.castSucc) (u j.succ)
        exact p.2.1.2.1 j
    have hw_nb : ∀ i : ℕ, (hi : i + 2 ≤ k + 1) →
        w ⟨i, by omega⟩ ≠ w ⟨i + 2, by omega⟩ := fun i hi ↦ by
      cases i with
      | zero =>
        change a ≠ u ⟨1, by omega⟩
        rw [show u ⟨1, by omega⟩ = c by simpa [Nat.min_eq_left hk] using p.2.2.2]
        exact hc_ne.symm
      | succ j =>
        change u ⟨j, by omega⟩ ≠ u ⟨j + 2, by omega⟩
        exact p.2.1.2.2 j (by omega)
    have hw0 : w 0 = a := by simp [w]
    have hw1 : w ⟨min 1 (k + 1), by omega⟩ = b := by
      rw [show (⟨min 1 (k + 1), by omega⟩ : Fin (k + 2)) = Fin.succ 0 from
        Fin.ext (by simp)]
      exact p.2.2.1
    ⟨⟨w, ⟨hw_adj, hw_nb⟩⟩, hw0, hw1⟩
  left_inv s := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [s.2.1]
    · simp
  right_inv p := by
    rcases p with ⟨⟨c, hc⟩, ⟨⟨u, hu⟩, hu0, hu1⟩⟩
    let w : Fin (k + 2) → W := Fin.cons a u
    have hc_eq : w (⟨2, by omega⟩ : Fin (k + 2)) = c := by
      have hidx : (⟨2, by omega⟩ : Fin (k + 2)) = Fin.succ (⟨1, by omega⟩ : Fin (k + 1)) := rfl
      rw [hidx]
      dsimp only [w]
      rw [Fin.cons_succ]
      simpa [Nat.min_eq_left hk] using hu1
    refine Sigma.ext (Subtype.ext hc_eq) ?_
    exact nbStart_heq hc_eq _ _ (funext fun i ↦ Fin.cons_succ (α := fun _ ↦ W) a u i)

private lemma nbExtSum_eq_one {W : Type*} [Fintype W] (H : SimpleGraph W) [H.LocallyFinite]
    (hmin : ∀ w : W, 2 ≤ H.degree w) :
    ∀ (k : ℕ), 1 ≤ k → ∀ {a b : W}, H.Adj a b → nbExtSum H k a b = 1
  | 0, hk, _, _, _ => False.elim (by omega)
  | 1, _, _, _, hab => nbExtSum_one H hab
  | k + 2, _, a, b, hab => by
    classical
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hcard : ((H.neighborFinset b).erase a).card = H.degree b - 1 := by
      rw [Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm),
        H.card_neighborFinset_eq_degree]
    have hdeg_pos : (0 : ℝ) < (H.degree b : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ H.degree b := by exact_mod_cast hmin b
      linarith
    have heq : nbExtSum H (k + 2) a b =
        ∑ p : Σ c : {c : W // c ∈ (H.neighborFinset b).erase a}, NBStart H (k + 1) b c.1,
          (1 / ((H.degree b : ℝ) - 1)) * (1 / nbWeightProd H (k + 1) p.2.1.1) := by
      rw [nbExtSum]
      refine Fintype.sum_equiv (nbStartSuccEquiv H hk1 hab)
        (fun s ↦ 1 / nbWeightProd H (k + 2) s.1.1)
        (fun p ↦ (1 / ((H.degree b : ℝ) - 1)) * (1 / nbWeightProd H (k + 1) p.2.1.1))
        fun s ↦ ?_
      have hprod := nbWeightProd_succ_eq (H := H) hk1 s.1.1
      have hs1 : s.1.1 1 = b := by simpa using s.2.2
      rw [hs1] at hprod
      rw [hprod, one_div_mul_one_div]
      rfl
    rw [heq, Fintype.sum_sigma]
    simp_rw [← Finset.mul_sum]
    have hih : ∀ c : {c : W // c ∈ (H.neighborFinset b).erase a},
        (∑ u : NBStart H (k + 1) b c.1, 1 / nbWeightProd H (k + 1) u.1.1) = 1 := fun c ↦ by
      have hc_adj : H.Adj b c.1 := (H.mem_neighborFinset b c.1).mp (Finset.mem_erase.mp c.2).2
      have hrec := nbExtSum_eq_one H hmin (k + 1) hk1 hc_adj
      rw [nbExtSum] at hrec
      convert hrec
    rw [Finset.sum_congr rfl fun c _ ↦ hih c]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard, nsmul_eq_mul]
    have h2 : 2 ≤ H.degree b := hmin b
    have hcast : ((H.degree b - 1 : ℕ) : ℝ) = (H.degree b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    field_simp [hdeg_pos.ne']

private def nbWalkSplitEquiv {W : Type*} (H : SimpleGraph W) {r j : ℕ}
    (hj1 : 1 ≤ j) (hjr : j < r) :
    NBWalk H r ≃
      Σ d : NBDart H, NBStart H j d.1.2 d.1.1 × NBStart H (r - j + 1) d.1.1 d.1.2 where
  toFun w :=
    let d : W × W := (w.1 ⟨j - 1, by omega⟩, w.1 ⟨j, by omega⟩)
    have hd_adj : H.Adj d.1 d.2 := by
      have h := w.2.1 ⟨j - 1, by omega⟩
      have h0 : (⟨j - 1, by omega⟩ : Fin r).castSucc = (⟨j - 1, by omega⟩ : Fin (r + 1)) := rfl
      have h1 : (⟨j - 1, by omega⟩ : Fin r).succ = (⟨j, by omega⟩ : Fin (r + 1)) :=
        Fin.ext (by simp; omega)
      rwa [h0, h1] at h
    let wL : Fin (j + 1) → W := fun i ↦ w.1 ⟨j - i.1, by omega⟩
    have hwL_nb : IsNBWalkSeq H wL :=
      ⟨fun i ↦ by
        have hstep := w.2.1 ⟨j - i.1 - 1, by omega⟩
        have h0 : (⟨j - i.1 - 1, by omega⟩ : Fin r).castSucc =
            (⟨j - i.1 - 1, by omega⟩ : Fin (r + 1)) := rfl
        have h1 : (⟨j - i.1 - 1, by omega⟩ : Fin r).succ =
            (⟨j - i.1, by omega⟩ : Fin (r + 1)) := Fin.ext (by simp; omega)
        rw [h0, h1] at hstep
        have hcs : wL i.castSucc = w.1 ⟨j - i.1, by omega⟩ := rfl
        have hsc : wL i.succ = w.1 ⟨j - i.1 - 1, by omega⟩ :=
          congrArg w.1 (Fin.ext (by simp [Fin.val_succ]; omega))
        rw [hcs, hsc]
        exact hstep.symm,
        fun i hi ↦ by
          have hnb := w.2.2 (j - i - 2) (by omega)
          intro heq
          apply hnb.symm
          simpa [wL, show j - i - 2 + 2 = j - i by omega,
            show j - (i + 2) = j - i - 2 by omega] using heq⟩
    let wR : Fin (r - j + 2) → W := fun i ↦ w.1 ⟨(j - 1) + i.1, by omega⟩
    have hwR_nb : IsNBWalkSeq H wR :=
      ⟨fun i ↦ by
        have hstep := w.2.1 ⟨(j - 1) + i.1, by omega⟩
        have h0 : (⟨(j - 1) + i.1, by omega⟩ : Fin r).castSucc =
            (⟨(j - 1) + i.1, by omega⟩ : Fin (r + 1)) := rfl
        have h1 : (⟨(j - 1) + i.1, by omega⟩ : Fin r).succ =
            (⟨(j - 1) + (i.1 + 1), by omega⟩ : Fin (r + 1)) := Fin.ext (by simp; omega)
        rw [h0, h1] at hstep
        exact hstep,
        fun i hi ↦ by
          simpa [wR, Nat.add_assoc] using w.2.2 ((j - 1) + i) (by omega)⟩
    have hwL0 : wL 0 = d.2 := rfl
    have hwL1 : wL ⟨min 1 j, by omega⟩ = d.1 := by
      simp [wL, Nat.min_eq_left hj1, d]
    have hwR0 : wR 0 = d.1 := by simp [wR, d]
    have hwR1 : wR ⟨min 1 (r - j + 1), by omega⟩ = d.2 := by
      simp [wR, show j - 1 + 1 = j by omega, d]
    ⟨⟨d, hd_adj⟩, ⟨⟨wL, hwL_nb⟩, hwL0, hwL1⟩, ⟨⟨wR, hwR_nb⟩, hwR0, hwR1⟩⟩
  invFun p :=
    let d := p.1.1
    let wL := p.2.1
    let wR := p.2.2
    let w : Fin (r + 1) → W := fun i ↦
      if hi : i.1 ≤ j then wL.1.1 ⟨j - i.1, by omega⟩ else wR.1.1 ⟨i.1 - (j - 1), by omega⟩
    have hw_j : w ⟨j, by omega⟩ = d.2 := by
      simp only [w, le_refl, ↓reduceDIte, Nat.sub_self]; exact wL.2.1
    have hw_jm1 : w ⟨j - 1, by omega⟩ = d.1 := by
      simp only [w, show j - 1 ≤ j by omega, ↓reduceDIte]
      simpa [Nat.min_eq_left hj1, show j - (j - 1) = 1 by omega] using wL.2.2
    have hw_R1 : wR.1.1 ⟨1, by omega⟩ = d.2 := by
      simpa [Nat.min_eq_left (by omega : 1 ≤ r - j + 1)] using wR.2.2
    have hw_adj : ∀ i : Fin r, H.Adj (w i.castSucc) (w i.succ) := fun i ↦ by
      by_cases hij : i.1 + 1 ≤ j
      · have hi0 : i.1 ≤ j := by omega
        have hstep := wL.1.2.1 ⟨j - i.1 - 1, by omega⟩
        simp only [w, hi0, hij, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
        have heq1 : (⟨j - i.1, by omega⟩ : Fin (j + 1)) = (⟨j - i.1 - 1, by omega⟩ : Fin j).succ :=
          Fin.ext (by simp; omega)
        have heq2 : (⟨j - (i.1 + 1), by omega⟩ : Fin (j + 1)) =
            (⟨j - i.1 - 1, by omega⟩ : Fin j).castSucc := Fin.ext (by simp; omega)
        rw [heq1, heq2]
        exact hstep.symm
      · have hjle : j ≤ i.1 := by omega
        rcases eq_or_lt_of_le hjle with hij_eq | hj_lt
        · have h1 : w i.castSucc = d.2 := by
            rw [← hw_j]
            exact congrArg w (Fin.ext (by simp [Fin.val_castSucc, ← hij_eq]))
          have h2 : w i.succ = wR.1.1 ⟨2, by omega⟩ := by
            simp only [w, Fin.val_succ, show ¬ (i.1 + 1 ≤ j) by omega, ↓reduceDIte]
            exact congrArg wR.1.1 (Fin.ext (by simp; omega))
          have hstep := wR.1.2.1 ⟨1, by omega⟩
          have h0 : (⟨1, by omega⟩ : Fin (r - j + 1)).castSucc =
              (⟨1, by omega⟩ : Fin (r - j + 2)) := rfl
          have h1s : (⟨1, by omega⟩ : Fin (r - j + 1)).succ =
              (⟨2, by omega⟩ : Fin (r - j + 2)) := rfl
          rw [h0, h1s, show wR.1.1 ⟨1, by omega⟩ = d.2 from hw_R1] at hstep
          rwa [h1, h2]
        · have hnot0 : ¬ i.1 ≤ j := by omega
          have hnot1 : ¬ i.1 + 1 ≤ j := by omega
          simp only [w, hnot0, hnot1, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
          have hstep := wR.1.2.1 ⟨i.1 - (j - 1), by omega⟩
          have h0 : (⟨i.1 - (j - 1), by omega⟩ : Fin (r - j + 1)).castSucc =
              (⟨i.1 - (j - 1), by omega⟩ : Fin (r - j + 2)) := rfl
          have h1s : (⟨i.1 - (j - 1), by omega⟩ : Fin (r - j + 1)).succ =
              (⟨i.1 + 1 - (j - 1), by omega⟩ : Fin (r - j + 2)) := Fin.ext (by simp; omega)
          rwa [h0, h1s] at hstep
    have hw_nb : ∀ i : ℕ, (hi : i + 2 ≤ r) → w ⟨i, by omega⟩ ≠ w ⟨i + 2, by omega⟩ := by
      intro i hi
      by_cases hij2 : i + 2 ≤ j
      · simp only [w, show i ≤ j by omega, hij2, ↓reduceDIte]
        have hnb := wL.1.2.2 (j - (i + 2)) (by omega)
        intro heq
        apply hnb.symm
        simpa [show j - (i + 2) + 2 = j - i by omega] using heq
      · by_cases hij : i ≤ j
        · have hij_cases : i = j - 1 ∨ i = j := by omega
          rcases hij_cases with hi_eq | hi_eq
          · have h1 : w ⟨i, by omega⟩ = wR.1.1 0 := by
              rw [show (⟨i, by omega⟩ : Fin (r + 1)) = ⟨j - 1, by omega⟩ from
                Fin.ext (by simp [hi_eq]), hw_jm1]
              exact wR.2.1.symm
            have h2 : w ⟨i + 2, by omega⟩ = wR.1.1 ⟨2, by omega⟩ := by
              simp only [w, show ¬ (i + 2 ≤ j) by omega, ↓reduceDIte]
              exact congrArg wR.1.1 (Fin.ext (by simp; omega))
            rw [h1, h2]
            exact wR.1.2.2 0 (by omega)
          · have h1 : w ⟨i, by omega⟩ = wR.1.1 ⟨1, by omega⟩ := by
              rw [show (⟨i, by omega⟩ : Fin (r + 1)) = ⟨j, by omega⟩ from
                Fin.ext (by simp [hi_eq]), hw_j]
              exact hw_R1.symm
            have h2 : w ⟨i + 2, by omega⟩ = wR.1.1 ⟨3, by omega⟩ := by
              simp only [w, show ¬ (i + 2 ≤ j) by omega, ↓reduceDIte]
              exact congrArg wR.1.1 (Fin.ext (by simp; omega))
            rw [h1, h2]
            exact wR.1.2.2 1 (by omega)
        · have hnot0 : ¬ i ≤ j := hij
          have hnot2 : ¬ i + 2 ≤ j := by omega
          simp only [w, hnot0, hnot2, ↓reduceDIte]
          simpa [show i + 2 - (j - 1) = i - (j - 1) + 2 by omega] using
            wR.1.2.2 (i - (j - 1)) (by omega)
    ⟨w, ⟨hw_adj, hw_nb⟩⟩
  left_inv w := by
    ext ⟨i, hi⟩
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceDIte]
      exact congrArg w.1 (Fin.ext (by simp; omega))
    · simp only [hij, ↓reduceDIte]
      exact congrArg w.1 (Fin.ext (by simp; omega))
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨wL, hwL⟩, hwL0, hwL1⟩, ⟨⟨wR, hwR⟩, hwR0, hwR1⟩⟩
    have hL0 : wL 0 = b := hwL0
    have hL1 : wL ⟨1, by omega⟩ = a := by simpa [Nat.min_eq_left hj1] using hwL1
    have hR0 : wR 0 = a := hwR0
    have hR1 : wR ⟨1, by omega⟩ = b := by
      simpa [Nat.min_eq_left (by omega : 1 ≤ r - j + 1)] using hwR1
    let w_lhs : Fin (r + 1) → W := fun i ↦
      if hi : i.1 ≤ j then wL ⟨j - i.1, by omega⟩ else wR ⟨i.1 - (j - 1), by omega⟩
    have hw_lhs_jm1 : w_lhs ⟨j - 1, by omega⟩ = a := by
      simp only [w_lhs, show j - 1 ≤ j by omega, ↓reduceDIte]
      exact (congrArg wL (Fin.ext (by simp; omega))).trans hL1
    have hw_lhs_j : w_lhs ⟨j, by omega⟩ = b := by
      simp [w_lhs, hL0]
    have hd_adj' : H.Adj (w_lhs ⟨j - 1, by omega⟩) (w_lhs ⟨j, by omega⟩) := by
      rw [hw_lhs_jm1, hw_lhs_j]; exact hab
    have hd_eq :
        (⟨(w_lhs ⟨j - 1, by omega⟩, w_lhs ⟨j, by omega⟩), hd_adj'⟩ : NBDart H) = ⟨(a, b), hab⟩ :=
      Subtype.ext (Prod.ext hw_lhs_jm1 hw_lhs_j)
    have hL_fn : (fun i : Fin (j + 1) ↦ w_lhs ⟨j - i.1, by omega⟩) = wL := by
      ext ⟨i, hi⟩
      simp [w_lhs, show j - i ≤ j by omega, show j - (j - i) = i by omega]
    have hR_fn : (fun i : Fin (r - j + 2) ↦ w_lhs ⟨(j - 1) + i.1, by omega⟩) = wR := by
      ext ⟨i, hi⟩
      cases i with
      | zero => simp [w_lhs, show j - 1 ≤ j by omega, show j - (j - 1) = 1 by omega, hL1, hR0]
      | succ m =>
        cases m with
        | zero =>
          simp only [w_lhs, show (j - 1) + 1 = j by omega, le_refl, ↓reduceDIte,
            Nat.sub_self]
          rw [show (⟨0, _⟩ : Fin (j + 1)) = 0 from rfl, hL0]
          exact hR1.symm
        | succ n =>
          simp [w_lhs, show ¬ ((j - 1) + (n + 2) ≤ j) by omega,
            show (j - 1) + (n + 2) - (j - 1) = n + 2 by omega]
    refine Sigma.ext hd_eq ?_
    let dL : NBDart H := ⟨(w_lhs ⟨j - 1, by omega⟩, w_lhs ⟨j, by omega⟩), hd_adj'⟩
    have ha_eq : dL.1.2 = (⟨(a, b), hab⟩ : NBDart H).1.2 := hw_lhs_j
    have hb_eq : dL.1.1 = (⟨(a, b), hab⟩ : NBDart H).1.1 := hw_lhs_jm1
    have hL_heq :
        ∀ (hw1 : IsNBWalkSeq H (fun i : Fin (j + 1) ↦ w_lhs ⟨j - i.1, by omega⟩))
          (h0 : w_lhs ⟨j - 0, by omega⟩ = dL.1.2)
          (h1 : w_lhs ⟨j - min 1 j, by omega⟩ = dL.1.1),
          HEq (⟨⟨fun i : Fin (j + 1) ↦ w_lhs ⟨j - i.1, by omega⟩, hw1⟩, h0, h1⟩ :
                NBStart H j dL.1.2 dL.1.1)
              (⟨⟨wL, hwL⟩, hwL0, hwL1⟩ :
                NBStart H j (⟨(a, b), hab⟩ : NBDart H).1.2 (⟨(a, b), hab⟩ : NBDart H).1.1) := by
      intro hw1 h0 h1
      have ha1 : dL.1.2 = (⟨(a, b), hab⟩ : NBDart H).1.2 := ha_eq
      have hb1 : dL.1.1 = (⟨(a, b), hab⟩ : NBDart H).1.1 := hb_eq
      obtain ⟨s₁, hs₁_eq⟩ :
          ∃ s₁ : NBStart H j dL.1.2 dL.1.1,
            s₁ = ⟨⟨fun i : Fin (j + 1) ↦ w_lhs ⟨j - i.1, by omega⟩, hw1⟩, h0, h1⟩ := ⟨_, rfl⟩
      rw [← hs₁_eq]
      have hfn₁ : s₁.1.1 = wL := by rw [hs₁_eq]; exact hL_fn
      revert hfn₁
      subst ha1 hb1
      intro hfn₁
      exact heq_of_eq (Subtype.ext (Subtype.ext hfn₁))
    have hR_heq :
        ∀ (hw2 : IsNBWalkSeq H (fun i : Fin (r - j + 1 + 1) ↦ w_lhs ⟨(j - 1) + i.1, by omega⟩))
          (h0 : w_lhs ⟨(j - 1) + 0, by omega⟩ = dL.1.1)
          (h1 : w_lhs ⟨(j - 1) + min 1 (r - j + 1), by omega⟩ = dL.1.2),
          HEq (⟨⟨fun i : Fin (r - j + 1 + 1) ↦ w_lhs ⟨(j - 1) + i.1, by omega⟩, hw2⟩, h0, h1⟩ :
                NBStart H (r - j + 1) dL.1.1 dL.1.2)
              (⟨⟨wR, hwR⟩, hwR0, hwR1⟩ :
                NBStart H (r - j + 1) (⟨(a, b), hab⟩ : NBDart H).1.1
                  (⟨(a, b), hab⟩ : NBDart H).1.2) := by
      intro hw2 h0 h1
      have ha2 : dL.1.1 = (⟨(a, b), hab⟩ : NBDart H).1.1 := hb_eq
      have hb2 : dL.1.2 = (⟨(a, b), hab⟩ : NBDart H).1.2 := ha_eq
      obtain ⟨s₂, hs₂_eq⟩ :
          ∃ s₂ : NBStart H (r - j + 1) dL.1.1 dL.1.2,
            s₂ = ⟨⟨fun i : Fin (r - j + 1 + 1) ↦ w_lhs ⟨(j - 1) + i.1, by omega⟩, hw2⟩, h0, h1⟩ :=
        ⟨_, rfl⟩
      rw [← hs₂_eq]
      have hfn₂ : s₂.1.1 = wR := by rw [hs₂_eq]; exact hR_fn
      revert hfn₂
      subst ha2 hb2
      intro hfn₂
      exact heq_of_eq (Subtype.ext (Subtype.ext hfn₂))
    have hpair :
        ∀ (s₁ : NBStart H j dL.1.2 dL.1.1) (s₂ : NBStart H (r - j + 1) dL.1.1 dL.1.2),
          HEq s₁ (⟨⟨wL, hwL⟩, hwL0, hwL1⟩ :
            NBStart H j (⟨(a, b), hab⟩ : NBDart H).1.2 (⟨(a, b), hab⟩ : NBDart H).1.1) →
          HEq s₂ (⟨⟨wR, hwR⟩, hwR0, hwR1⟩ :
            NBStart H (r - j + 1) (⟨(a, b), hab⟩ : NBDart H).1.1 (⟨(a, b), hab⟩ : NBDart H).1.2) →
          HEq (s₁, s₂)
            ((⟨⟨wL, hwL⟩, hwL0, hwL1⟩ :
              NBStart H j (⟨(a, b), hab⟩ : NBDart H).1.2 (⟨(a, b), hab⟩ : NBDart H).1.1),
             (⟨⟨wR, hwR⟩, hwR0, hwR1⟩ :
              NBStart H (r - j + 1) (⟨(a, b), hab⟩ : NBDart H).1.1
                (⟨(a, b), hab⟩ : NBDart H).1.2)) := by
      intro s₁ s₂ hs₁ hs₂
      have ha1 : dL.1.2 = (⟨(a, b), hab⟩ : NBDart H).1.2 := ha_eq
      have hb1 : dL.1.1 = (⟨(a, b), hab⟩ : NBDart H).1.1 := hb_eq
      subst ha1 hb1
      rw [heq_eq_eq] at hs₁ hs₂
      exact heq_of_eq (Prod.ext hs₁ hs₂)
    exact hpair _ _
      (hL_heq _
        (by simp only [w_lhs, Nat.sub_zero, le_refl, ↓reduceDIte, Nat.sub_self]
            rw [show (⟨0, _⟩ : Fin (j + 1)) = 0 from rfl, hL0]; exact ha_eq.symm)
        (by simp only [w_lhs, Nat.min_eq_left hj1, show j - 1 ≤ j by omega, ↓reduceDIte]
            exact ((congrArg wL (Fin.ext (by simp; omega))).trans hL1).trans hb_eq.symm))
      (hR_heq _
        (by simp only [w_lhs, Nat.add_zero, show j - 1 ≤ j by omega, ↓reduceDIte]
            exact ((congrArg wL (Fin.ext (by simp; omega))).trans hL1).trans hb_eq.symm)
        (by simp only [w_lhs, Nat.min_eq_left (by omega : 1 ≤ r - j + 1),
              show (j - 1) + 1 = j by omega, le_refl, ↓reduceDIte, Nat.sub_self]
            rw [show (⟨0, _⟩ : Fin (j + 1)) = 0 from rfl, hL0]; exact ha_eq.symm))

private lemma sum_nbWalk_weight_eq_one_and_marginal {W : Type*} [Fintype W]
    (H : SimpleGraph W) [H.LocallyFinite] [Fintype H.edgeSet] {r : ℕ} [Fintype (NBWalk H r)]
    (hmin : ∀ w : W, 2 ≤ H.degree w)
    (hE_pos : 0 < Fintype.card H.edgeSet) (hr : 2 ≤ r) :
    let D : ℝ := 2 * (Fintype.card H.edgeSet : ℝ)
    (∑ w : NBWalk H r, 1 / (D * nbWeightProd H r w.1)) = 1 ∧
      ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjr : j < r) → ∀ g : W → ℝ,
        (∑ w : NBWalk H r, (1 / (D * nbWeightProd H r w.1)) * g (w.1 ⟨j, by omega⟩)) =
          (1 / D) * ∑ v : W, (H.degree v : ℝ) * g v := by
  classical
  have hsum_deg : ∑ v : W, H.degree v = 2 * Fintype.card H.edgeSet := by
    rw [← H.edgeFinset_card]
    convert H.sum_degrees_eq_twice_card_edges
  have hD_eq : (Fintype.card (NBDart H) : ℝ) = 2 * (Fintype.card H.edgeSet : ℝ) := by
    have hdart : Fintype.card (NBDart H) = ∑ v : W, H.degree v := by
      have hsum : (∑ v : W, H.degree v) = (∑ v : W, (H.neighborFinset v).card) :=
        Finset.sum_congr rfl fun v _ ↦ (H.card_neighborFinset_eq_degree v).symm
      rw [hsum, ← Finset.card_sigma, ← Finset.card_univ (α := NBDart H)]
      refine Finset.card_bij (fun d _ ↦ ⟨d.1.1, d.1.2⟩)
        (fun d _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          (H.mem_neighborFinset d.1.1 d.1.2).mpr d.2⟩)
        (fun d₁ _ d₂ _ heq ↦ by
          have ha : d₁.1.1 = d₂.1.1 := congrArg Sigma.fst heq
          have hb : d₁.1.2 = d₂.1.2 := by
            have := congrArg (fun p : Σ _ : W, W ↦ p.2) heq
            exact this
          exact Subtype.ext (Prod.ext ha hb))
        fun p hp ↦ ⟨⟨(p.1, p.2), (H.mem_neighborFinset p.1 p.2).mp (Finset.mem_sigma.mp hp).2⟩,
          Finset.mem_univ _, rfl⟩
    rw [hdart]
    exact_mod_cast hsum_deg
  have hD_pos : (0 : ℝ) < Fintype.card (NBDart H) := by
    rw [hD_eq]
    have hE_real : (0 : ℝ) < Fintype.card H.edgeSet := Nat.cast_pos.mpr hE_pos
    positivity
  have hmarg : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjr : j < r) → ∀ g : W → ℝ,
      (∑ w : NBWalk H r,
        (1 / ((Fintype.card (NBDart H) : ℝ) * nbWeightProd H r w.1)) *
          g (w.1 ⟨j, by omega⟩)) =
        (1 / (Fintype.card (NBDart H) : ℝ)) * ∑ v : W, (H.degree v : ℝ) * g v := by
    intro j hj1 hjr g
    have heq :
        (∑ w : NBWalk H r,
          (1 / ((Fintype.card (NBDart H) : ℝ) * nbWeightProd H r w.1)) *
            g (w.1 ⟨j, by omega⟩)) =
          ∑ p : Σ d : NBDart H, NBStart H j d.1.2 d.1.1 × NBStart H (r - j + 1) d.1.1 d.1.2,
            (1 / (Fintype.card (NBDart H) : ℝ)) *
              ((1 / nbWeightProd H j p.2.1.1.1) * (1 / nbWeightProd H (r - j + 1) p.2.2.1.1) *
                g p.1.1.2) := by
      refine Fintype.sum_equiv (nbWalkSplitEquiv H hj1 hjr) _ _ fun w ↦ ?_
      dsimp only [nbWalkSplitEquiv, Equiv.coe_fn_mk]
      have hsplit := nbWeightProd_split (H := H) hj1 hjr w.1
      rw [hsplit]
      ring
    rw [heq, Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ d : NBDart H,
        (∑ x : NBStart H j d.1.2 d.1.1, ∑ y : NBStart H (r - j + 1) d.1.1 d.1.2,
          (1 / (Fintype.card (NBDart H) : ℝ)) *
            ((1 / nbWeightProd H j x.1.1) * (1 / nbWeightProd H (r - j + 1) y.1.1) * g d.1.2)) =
          (1 / (Fintype.card (NBDart H) : ℝ)) * g d.1.2 := fun d ↦ by
      have hL : (∑ x : NBStart H j d.1.2 d.1.1, 1 / nbWeightProd H j x.1.1) = 1 := by
        have hrec := nbExtSum_eq_one H hmin j hj1 d.2.symm
        rw [nbExtSum] at hrec
        convert hrec
      have hR : (∑ y : NBStart H (r - j + 1) d.1.1 d.1.2,
          1 / nbWeightProd H (r - j + 1) y.1.1) = 1 := by
        have hrec := nbExtSum_eq_one H hmin (r - j + 1) (by omega) d.2
        rw [nbExtSum] at hrec
        convert hrec
      calc (∑ x : NBStart H j d.1.2 d.1.1, ∑ y : NBStart H (r - j + 1) d.1.1 d.1.2,
            (1 / (Fintype.card (NBDart H) : ℝ)) *
              ((1 / nbWeightProd H j x.1.1) * (1 / nbWeightProd H (r - j + 1) y.1.1) * g d.1.2))
          = (1 / (Fintype.card (NBDart H) : ℝ)) * g d.1.2 *
              ((∑ x : NBStart H j d.1.2 d.1.1, 1 / nbWeightProd H j x.1.1) *
                (∑ y : NBStart H (r - j + 1) d.1.1 d.1.2,
                  1 / nbWeightProd H (r - j + 1) y.1.1)) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            ring
        _ = (1 / (Fintype.card (NBDart H) : ℝ)) * g d.1.2 := by rw [hL, hR, mul_one, mul_one]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    have hsum_dart : (∑ d : NBDart H, g d.1.2) = ∑ v : W, (H.degree v : ℝ) * g v := by
      have hfib : (∑ d : NBDart H, g d.1.2) =
          ∑ v : W, ∑ _u ∈ H.neighborFinset v, g v := by
        rw [← Finset.sum_sigma (Finset.univ : Finset W) (fun v ↦ H.neighborFinset v)
          (fun p ↦ g p.1)]
        refine Finset.sum_bij' (fun d _ ↦ ⟨d.1.2, d.1.1⟩)
          (fun p hp ↦ ⟨(p.2, p.1),
            ((H.mem_neighborFinset p.1 p.2).mp (Finset.mem_sigma.mp hp).2).symm⟩)
          (fun d _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            (H.mem_neighborFinset d.1.2 d.1.1).mpr d.2.symm⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul]
    exact hsum_dart
  refine ⟨?_, fun j hj1 hjr g ↦ ?_⟩
  · have h1 := hmarg 1 le_rfl (by omega) (fun _ ↦ 1)
    simp_rw [mul_one] at h1
    have hsum_deg_real : (∑ v : W, (H.degree v : ℝ)) = (Fintype.card (NBDart H) : ℝ) := by
      rw [hD_eq]; exact_mod_cast hsum_deg
    rw [hsum_deg_real, one_div_mul_cancel hD_pos.ne'] at h1
    simpa only [hD_eq] using h1
  · simpa only [hD_eq] using hmarg j hj1 hjr g

/-- **Alon–Hoory–Linial non-backtracking walk entropy bound (degree ∈ `{2, 3}`)**:
any finite simple graph `H` with minimum degree at least `2`, maximum degree at most `3`,
girth strictly greater than `2 * r` (`1 ≤ r`), and `(6 / 5) * |W| < |E(H)|` satisfies
`2 ^ ((r - 1) / 5) ≤ |W|`. -/
theorem card_ge_two_pow_of_girth_of_dense {W : Type*} [Fintype W] (H : SimpleGraph W)
    [H.LocallyFinite] [Fintype H.edgeSet] {r : ℕ} (hr : 1 ≤ r) (hmin : ∀ w : W, 2 ≤ H.degree w)
    (hmax : ∀ w : W, H.degree w ≤ 3)
    (hgirth : ∀ u : W, ∀ c : H.Walk u u, c.IsCycle → 2 * r < c.length)
    (hdense : (6 : ℝ) / 5 * Fintype.card W < Fintype.card H.edgeSet) :
    (2 : ℝ) ^ (((r : ℝ) - 1) / 5) ≤ (Fintype.card W : ℝ) := by
  classical
  have hE_pos : 0 < Fintype.card H.edgeSet := by
    by_contra h0
    have hE0 : Fintype.card H.edgeSet = 0 := by omega
    rw [hE0] at hdense
    have hW_nonneg : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
    linarith
  have hW_pos : 0 < Fintype.card W := by
    by_contra h0
    have hW0 : Fintype.card W = 0 := by omega
    rw [Fintype.card_eq_zero_iff] at hW0
    have hE0 : Fintype.card H.edgeSet = 0 := Fintype.card_eq_zero
    omega
  rcases eq_or_lt_of_le hr with rfl | hr2
  · norm_num
    exact_mod_cast hW_pos
  · set D : ℝ := 2 * (Fintype.card H.edgeSet : ℝ)
    have hD_pos : 0 < D := by positivity
    let μ : NBWalk H r → ℝ := fun w ↦ 1 / (D * nbWeightProd H r w.1)
    let X : NBWalk H r → ℝ := fun w ↦
      ∑ i ∈ Finset.Ico 1 r,
        ((H.degree (w.1 ⟨i % (r + 1), Nat.mod_lt i (Nat.succ_pos r)⟩) : ℝ) - 2)
    obtain ⟨hsum1, hmarg⟩ := sum_nbWalk_weight_eq_one_and_marginal H hmin hE_pos hr2
    have hμ_nn : ∀ w ∈ (Finset.univ : Finset (NBWalk H r)), 0 ≤ μ w := fun w _ ↦ by
      have hwp := nbWeightProd_pos hmin r w.1
      dsimp only [μ]; positivity
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (2 : ℝ) ^ x) :=
      convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)
    have hjensen := hconv.map_sum_le (t := Finset.univ) (w := μ) (p := X) hμ_nn hsum1
      (fun w _ ↦ Set.mem_univ (X w))
    have hRHS_eq : (∑ w : NBWalk H r, μ w * (2 : ℝ) ^ X w) =
        (Fintype.card (NBWalk H r) : ℝ) / D := by
      have hterm : ∀ w : NBWalk H r, μ w * (2 : ℝ) ^ X w = 1 / D := fun w ↦ by
        have hpow : (2 : ℝ) ^ X w = nbWeightProd H r w.1 :=
          (nbWeightProd_eq_two_pow hmin hmax r w.1).symm
        have hwp := nbWeightProd_pos hmin r w.1
        dsimp only [μ]
        rw [hpow]
        field_simp [hD_pos.ne', hwp.ne']
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    have hLHS_exp : (∑ w : NBWalk H r, μ w * X w) =
        ((r : ℝ) - 1) * ((1 / D) * ∑ v : W, (H.degree v : ℝ) * ((H.degree v : ℝ) - 2)) := by
      have hswap : (∑ w : NBWalk H r, μ w * X w) =
          ∑ i ∈ Finset.Ico 1 r,
            ∑ w : NBWalk H r, μ w *
              ((H.degree (w.1 ⟨i % (r + 1), Nat.mod_lt i (Nat.succ_pos r)⟩) : ℝ) - 2) := by
        simp_rw [X, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap]
      have hterm : ∀ i ∈ Finset.Ico 1 r,
          (∑ w : NBWalk H r, μ w *
              ((H.degree (w.1 ⟨i % (r + 1), Nat.mod_lt i (Nat.succ_pos r)⟩) : ℝ) - 2)) =
            (1 / D) * ∑ v : W, (H.degree v : ℝ) * ((H.degree v : ℝ) - 2) := fun i hi ↦ by
        rw [Finset.mem_Ico] at hi
        have heq_idx : ∀ w : NBWalk H r,
            w.1 ⟨i % (r + 1), Nat.mod_lt i (Nat.succ_pos r)⟩ = w.1 ⟨i, by omega⟩ := fun w ↦
          congrArg w.1 (Fin.ext (Nat.mod_eq_of_lt (by omega : i < r + 1)))
        have hrew :
            (∑ w : NBWalk H r, μ w *
              ((H.degree (w.1 ⟨i % (r + 1), Nat.mod_lt i (Nat.succ_pos r)⟩) : ℝ) - 2)) =
            ∑ w : NBWalk H r, μ w * ((H.degree (w.1 ⟨i, by omega⟩) : ℝ) - 2) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [heq_idx w]
        rw [hrew]
        dsimp only [μ, D]
        exact hmarg i hi.1 hi.2 (fun v ↦ (H.degree v : ℝ) - 2)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
    have hdeg_sum : ∑ v : W, (H.degree v : ℝ) * ((H.degree v : ℝ) - 2) =
        3 * D - 6 * (Fintype.card W : ℝ) := by
      have hpt : ∀ v : W, (H.degree v : ℝ) * ((H.degree v : ℝ) - 2) =
          3 * (H.degree v : ℝ) - 6 := fun v ↦ by
        have h2 := hmin v
        have h3 := hmax v
        rcases Nat.eq_or_lt_of_le h2 with hd2 | hgt2
        · rw [← hd2]; norm_num
        · have hd3 : H.degree v = 3 := by omega
          rw [hd3]; norm_num
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hsum_nat : ∑ v : W, H.degree v = 2 * Fintype.card H.edgeSet := by
        rw [← H.edgeFinset_card]
        convert H.sum_degrees_eq_twice_card_edges
      have hsum_d : (∑ v : W, (H.degree v : ℝ)) = D := by
        dsimp only [D]; exact_mod_cast hsum_nat
      rw [hsum_d]; ring
    have hhalf_lt : (1 / 2 : ℝ) <
        (1 / D) * ∑ v : W, (H.degree v : ℝ) * ((H.degree v : ℝ) - 2) := by
      rw [hdeg_sum, one_div_mul_eq_div, lt_div_iff₀ hD_pos]
      dsimp only [D] at hdense ⊢
      linarith
    have hexp_ge : ((r : ℝ) - 1) / 5 ≤ ∑ w : NBWalk H r, μ w * X w := by
      rw [hLHS_exp]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
        linarith
      nlinarith
    have hpow_le : (2 : ℝ) ^ (((r : ℝ) - 1) / 5) ≤ (Fintype.card (NBWalk H r) : ℝ) / D := by
      calc (2 : ℝ) ^ (((r : ℝ) - 1) / 5)
          ≤ (2 : ℝ) ^ (∑ w : NBWalk H r, μ w * X w) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
        _ ≤ ∑ w : NBWalk H r, μ w * (2 : ℝ) ^ X w := by
            simpa only [smul_eq_mul] using hjensen
        _ = (Fintype.card (NBWalk H r) : ℝ) / D := hRHS_eq
    have hinj_end : Function.Injective (fun w : NBWalk H r ↦ (w.1 0, w.1 (Fin.last r))) := by
      intro w₁ w₂ h
      have h0 : w₁.1 0 = w₂.1 0 := congrArg Prod.fst h
      have hl : w₁.1 (Fin.last r) = w₂.1 (Fin.last r) := congrArg Prod.snd h
      exact Subtype.ext (nbSeq_inj_of_girth hgirth w₁.2 w₂.2 h0 hl)
    have hNB_le : Fintype.card (NBWalk H r) ≤ Fintype.card W * Fintype.card W := by
      simpa [Fintype.card_prod] using Fintype.card_le_of_injective _ hinj_end
    have hNB_real : (Fintype.card (NBWalk H r) : ℝ) ≤ (Fintype.card W : ℝ) * Fintype.card W := by
      exact_mod_cast hNB_le
    have h2W_lt_D : 2 * (Fintype.card W : ℝ) < D := by
      dsimp only [D]; linarith [show (0 : ℝ) < Fintype.card W from by exact_mod_cast hW_pos]
    have hcard_lt : (Fintype.card (NBWalk H r) : ℝ) / D ≤ (Fintype.card W : ℝ) := by
      rw [div_le_iff₀ hD_pos]
      have hW_nn : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
      nlinarith
    exact hpow_le.trans hcard_lt

/-- **Local edge sparsity for small sets in subcubic high-girth graphs**:
in any finite simple graph `G` with maximum degree at most `3` and girth strictly exceeding `2 * r`
(`1 ≤ r`), every vertex subset `U` with `|U| < 2 ^ ((r - 1) / 5)` satisfies
`inducedEdgeCount G U ≤ (6 / 5) * |U|`. -/
theorem card_induced_edges_le_of_girth_cubic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (r : ℕ) (hr : 1 ≤ r) (hmax : ∀ v : V, G.degree v ≤ 3)
    (hgirth : ∀ u : V, ∀ c : G.Walk u u, c.IsCycle → 2 * r < c.length)
    (U : Finset V) (hU : (U.card : ℝ) < (2 : ℝ) ^ (((r : ℝ) - 1) / 5)) :
    (inducedEdgeCount G U : ℝ) ≤ (6 : ℝ) / 5 * U.card := by
  classical
  by_contra hlt
  push Not at hlt
  let S : Finset (Finset V) := U.powerset.filter fun A ↦ (6 : ℝ) / 5 * A.card < inducedEdgeCount G A
  have hU_mem : U ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hlt⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image S Finset.card ⟨U, hU_mem⟩
  obtain ⟨hA_sub, hA_dense⟩ := Finset.mem_filter.mp hA_mem
  have hA_le_U : A.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hA_sub)
  let H := G.induce (A : Set V)
  have instLF : H.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  have hH_card : Fintype.card (A : Set V) = A.card := Fintype.card_coe A
  have hH_edges : Fintype.card H.edgeSet = inducedEdgeCount G A := by
    rw [inducedEdgeCount_eq_ncard]
    have himg : {e ∈ G.edgeSet | ∀ x ∈ e, x ∈ A} =
        (fun e : H.edgeSet ↦ e.1.map Subtype.val) '' Set.univ := by
      ext e
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨he, hA⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hx : x ∈ A := hA x (Sym2.mem_mk_left _ _)
          have hy : y ∈ A := hA y (Sym2.mem_mk_right _ _)
          refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he, by simp⟩
      · rintro ⟨e', he', rfl⟩
        induction e' using Sym2.ind with
        | _ x y =>
          refine ⟨he', fun z hz ↦ ?_⟩
          simp only [Sym2.map_mk, Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> exact Subtype.coe_prop _
    rw [himg, Set.ncard_image_of_injective _ (fun e₁ e₂ h ↦
      Subtype.ext (Sym2.map.injective Subtype.val_injective h)),
      ← Finset.coe_univ, Set.ncard_coe_finset, Finset.card_univ]
  have hH_max : ∀ w : (A : Set V), H.degree w ≤ 3 := fun w ↦ by
    have hinj : Finset.card ((H.neighborFinset w).map ⟨Subtype.val, Subtype.val_injective⟩) ≤
        (G.neighborFinset w.1).card := by
      refine Finset.card_le_card fun z hz ↦ ?_
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset] at hz ⊢
      obtain ⟨y, hy, rfl⟩ := hz
      exact hy
    rw [Finset.card_map, H.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hinj
    exact hinj.trans (hmax w.1)
  have hH_min : ∀ w : (A : Set V), 2 ≤ H.degree w := fun w ↦ by
    by_contra hlt2
    have hdeg_le : H.degree w ≤ 1 := by omega
    let A' := A.erase w.1
    have hA'_card : A'.card + 1 = A.card := Finset.card_erase_add_one w.2
    have hind_diff : inducedEdgeCount G A ≤ inducedEdgeCount G A' + H.degree w := by
      rw [inducedEdgeCount_def, inducedEdgeCount_def]
      let E_all := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ A
      let E_keep := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ A'
      let E_drop := E_all \ E_keep
      have hsub_keep : E_keep ⊆ E_all := fun e he ↦ by
        simp only [E_keep, E_all, Finset.mem_filter] at he ⊢
        exact ⟨he.1, fun x hx ↦ Finset.erase_subset _ _ (he.2 x hx)⟩
      have hcard_all : E_all.card = E_keep.card + E_drop.card := by
        have h := Finset.card_sdiff_add_card_eq_card hsub_keep
        change E_drop.card + E_keep.card = E_all.card at h
        omega
      have hdrop_le : E_drop.card ≤ H.degree w := by
        have hsub_img :
            E_drop ⊆ (H.neighborFinset w).image (fun u : (A : Set V) ↦ s(w.1, u.1)) := by
          intro e he
          obtain ⟨he_all, he_nkeep⟩ := Finset.mem_sdiff.mp he
          obtain ⟨heG, heA⟩ := Finset.mem_filter.mp he_all
          have hnot : ¬ ∀ x ∈ e, x ∈ A' := fun h ↦ he_nkeep (Finset.mem_filter.mpr ⟨heG, h⟩)
          push Not at hnot
          obtain ⟨x, hxe, hxA'⟩ := hnot
          have hxA : x ∈ A := heA x hxe
          have hxw : x = w.1 := by
            by_contra hne
            exact hxA' (Finset.mem_erase.mpr ⟨hne, hxA⟩)
          subst hxw
          obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
          have hyA : y ∈ A := heA y (Sym2.mem_mk_right _ _)
          have hadj : G.Adj w.1 y := G.mem_edgeFinset.mp heG
          refine Finset.mem_image.mpr ⟨⟨y, hyA⟩, ?_, rfl⟩
          exact (H.mem_neighborFinset w ⟨y, hyA⟩).mpr hadj
        calc E_drop.card
            ≤ ((H.neighborFinset w).image (fun u : (A : Set V) ↦ s(w.1, u.1))).card :=
              Finset.card_le_card hsub_img
          _ ≤ (H.neighborFinset w).card := Finset.card_image_le
          _ = H.degree w := H.card_neighborFinset_eq_degree w
      change inducedEdgeCount G A ≤ inducedEdgeCount G A' + H.degree w
      rw [inducedEdgeCount_def, inducedEdgeCount_def]
      change E_all.card ≤ E_keep.card + H.degree w
      omega
    have hA'_dense : (6 : ℝ) / 5 * A'.card < inducedEdgeCount G A' := by
      have h1 : 6 * A.card < 5 * inducedEdgeCount G A := by
        have : (6 * A.card : ℝ) < (5 * inducedEdgeCount G A : ℝ) := by linarith
        exact_mod_cast this
      have h2 : A.card = A'.card + 1 := hA'_card.symm
      have h3 : inducedEdgeCount G A ≤ inducedEdgeCount G A' + 1 := by omega
      have h4 : 6 * A'.card < 5 * inducedEdgeCount G A' := by omega
      have h4r : ((6 * A'.card : ℕ) : ℝ) < ((5 * inducedEdgeCount G A' : ℕ) : ℝ) := by
        exact_mod_cast h4
      push_cast at h4r
      linarith
    have hA'_mem : A' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hA_sub)),
        hA'_dense⟩
    have hmin_le := hA_min A' hA'_mem
    omega
  have hH_girth : ∀ u : (A : Set V), ∀ c : H.Walk u u, c.IsCycle → 2 * r < c.length := by
    intro u c hc
    have hcG := hc.map (f := (Embedding.induce (A : Set V)).toHom) Subtype.val_injective
    have hgt := hgirth u.1 _ hcG
    have hlen_eq : ∀ {x y : (A : Set V)} (p : H.Walk x y),
        (Walk.map (Embedding.induce (A : Set V)).toHom p).length = p.length := by
      intro x y p
      induction p with
      | nil => rfl
      | cons _ q ih => simp only [Walk.map_cons, Walk.length_cons, ih]
    exact hgt.trans_eq (hlen_eq c)
  have hH_dense : (6 : ℝ) / 5 * Fintype.card (A : Set V) < Fintype.card H.edgeSet := by
    rw [hH_card, hH_edges]; exact hA_dense
  have hbound := card_ge_two_pow_of_girth_of_dense H hr hH_min hH_max hH_girth hH_dense
  rw [hH_card] at hbound
  have hAU : (A.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hA_le_U
  linarith

end NonBacktrackingSparsity

end Papers.arxiv_2408_04599
