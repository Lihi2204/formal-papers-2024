module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
   Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, Xuding Zhu, "Sharing tea
   on a graph", arXiv:2405.15353, https://arxiv.org/abs/2405.15353v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: J. Pascal Gollin, Kevin Hendrey, Hao Huang,
Tony Huynh, Bojan Mohar, Sang-il Oum, Ningyuan Yang, Wei-Hsuan Yu, and Xuding Zhu,
"Sharing tea on a graph", arXiv:2405.15353 (v2), https://arxiv.org/abs/2405.15353v2.
Original paper copyright (c) 2025 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2405_15353/README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2405_15353.Approximation

/-!
# Shortest-Path Cascade Functional and Permutation Maxima

Shortest-path cascade functional $f_{(x_1, \dots, x_t); w}(a)$, suffix evaluations
$\phi_{i,w}(\sigma, a)$, enumeration maxima $\phi_{\sigma;w}(a)$, and global permutation maxima
$\phi_w(a)$ over enumerations $\sigma$ of $V(G) \setminus \{v\}$, formalizing the definitions and
Lemmas 3.1–3.3 of Section 3 (`\label{sec:second}`, `lines 436–527`) of J. P. Gollin, K. Hendrey,
H. Huang, T. Huynh, B. Mohar, S. Oum, N. Yang, W.-H. Yu, and X. Zhu, *Sharing tea on a graph*
(`arXiv:2405.15353v2`).

All declarations live in `namespace Papers.arxiv_2405_15353`.

## Main declarations

- `pathTargetFun`, `pathTargetFun_append_singleton`, `pathTargetFun_eq_sum_prod`: the recursive
  shortest-path cascade $f_{(x_1, \dots, x_t); w}(a)$, recursion, and
  closed form.
- `OtherVerts`, `enumSuffix`, `phiAt`, `phiEnumMax`, `phiMax`: suffix evaluations
  $\phi_{i,w}(\sigma, a)$ and maxima over enumerations of $V(G) \setminus \{v\}$.
- `strictMono_pathTargetFun_singleton`, `strictMono_pathTargetFun`, `strictMono_phiAt`: strict
  monotonicity in the initial weight $a$.
- `pathTargetFun_pair_le_swap_iff`: adjacent transposition order.
- `pathTargetFun_pair_shareOn_le_of_adj`: two-vertex edge-averaging contraction along an edge.
- `phiEnumMax_eq_phiAt`, `phiMax_eq_phiAt_of_monotone`: optimization over sorted enumerations of
  $V(G) \setminus \{v\}$.

## Source correspondence

- `arXivVersion2.tex`, §3 (`\label{sec:second}`, `lines 436–527`):
  - `lines 436–458`, `\label{eq:recursion}`: `pathTargetFun`, `pathTargetFun_nil`,
    `pathTargetFun_singleton`, `pathTargetFun_append_singleton`, `pathTargetFun_eq_sum_prod`.
  - `lines 461–468`: `OtherVerts`, `enumSuffix`, `phiAt`, `phiEnumMax`, `phiMax`.
  - `\label{lem-increasing}` (`lines 475–483`): `strictMono_pathTargetFun_singleton`,
    `strictMono_pathTargetFun`, `strictMono_phiAt`.
  - `\label{lem-order}` (`lines 485–502`): `pathTargetFun_pair_le_swap_iff`.
  - `\label{lem-order2}` (`lines 504–527`): `phiEnumMax_eq_phiAt`, `phiMax_eq_phiAt_of_monotone`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace Papers.arxiv_2405_15353

open SimpleGraph

/-! ### 1. Shortest-Path Cascade Functional `pathTargetFun` -/

section Cascade

variable {V : Type*}

/-- Recursive shortest-path cascade functional $f_{(x_1, \dots, x_t); w}(a)$ tracking the tea
weight at `v` after sequential shortest-path averaging steps from `x₁, ..., x_t` under weights `w`
and initial weight `a` at `v`. -/
noncomputable def pathTargetFun (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) (a : ℝ) : ℝ :=
  xs.foldl (fun acc x ↦ acc + ((w x : ℝ) - acc) / ((G.dist x v : ℝ) + 1)) a

lemma pathTargetFun_def (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (xs : List V) (a : ℝ) :
    pathTargetFun G v w xs a =
      xs.foldl (fun acc x ↦ acc + ((w x : ℝ) - acc) / ((G.dist x v : ℝ) + 1)) a := rfl

@[simp]
lemma pathTargetFun_nil (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (a : ℝ) :
    pathTargetFun G v w [] a = a := rfl

lemma pathTargetFun_singleton (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (x : V) (a : ℝ) :
    pathTargetFun G v w [x] a = a + ((w x : ℝ) - a) / ((G.dist x v : ℝ) + 1) := rfl

lemma pathTargetFun_singleton_eq (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (x : V) (a : ℝ) :
    pathTargetFun G v w [x] a =
      ((G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1)) * a +
        (w x : ℝ) / ((G.dist x v : ℝ) + 1) := by
  rw [pathTargetFun_singleton]
  have hd : ((G.dist x v : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma pathTargetFun_cons (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (x : V) (xs : List V) (a : ℝ) :
    pathTargetFun G v w (x :: xs) a = pathTargetFun G v w xs (pathTargetFun G v w [x] a) := rfl

@[simp]
lemma pathTargetFun_append (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs ys : List V) (a : ℝ) :
    pathTargetFun G v w (xs ++ ys) a = pathTargetFun G v w ys (pathTargetFun G v w xs a) :=
  List.foldl_append

/-- Recursion formula: appending `x` to `xs` updates `f_{xs; w}(a)` by
`(w x - f_{xs; w}(a)) / (d_G(x, v) + 1)`. -/
lemma pathTargetFun_append_singleton (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) (x : V) (a : ℝ) :
    pathTargetFun G v w (xs ++ [x]) a =
      pathTargetFun G v w xs a +
        ((w x : ℝ) - pathTargetFun G v w xs a) / ((G.dist x v : ℝ) + 1) := by
  rw [pathTargetFun_append, pathTargetFun_singleton]

private lemma prod_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∏ i : Fin (n + 1), f i = (∏ i : Fin n, f i.castSucc) * f (Fin.last n) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext k
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [huniv, Finset.prod_insert (by simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]),
    Finset.prod_map, mul_comm]
  rfl

private lemma sum_fin_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext k
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [huniv, Finset.sum_insert (by simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]),
    Finset.sum_map, add_comm]
  rfl

/-- Closed-form sum-product representation of $f_{(x_1, \dots, x_t); w}(a)$. -/
theorem pathTargetFun_eq_sum_prod (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) (a : ℝ) :
    pathTargetFun G v w xs a =
      (∏ i : Fin xs.length, (G.dist (xs[i]) v : ℝ) / ((G.dist (xs[i]) v : ℝ) + 1)) * a +
      ∑ i : Fin xs.length,
        (∏ j ∈ Finset.Ioi i, (G.dist (xs[j]) v : ℝ) / ((G.dist (xs[j]) v : ℝ) + 1)) *
          ((w (xs[i]) : ℝ) / ((G.dist (xs[i]) v : ℝ) + 1)) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys x ih =>
    rw [pathTargetFun_append, pathTargetFun_singleton_eq, ih]
    set n := ys.length
    have hlen : (ys ++ [x]).length = n + 1 := by simp [n]
    have hget_lt : ∀ (i : Fin n), (ys ++ [x])[i.1] = ys[i.1] := fun i ↦
      List.getElem_append_left i.2
    have hget_last : (ys ++ [x])[n] = x := by simp [n]
    have hprod_all :
        (∏ i : Fin (ys ++ [x]).length,
          (G.dist ((ys ++ [x])[i]) v : ℝ) / ((G.dist ((ys ++ [x])[i]) v : ℝ) + 1)) =
        ((G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1)) *
          ∏ i : Fin n, (G.dist (ys[i]) v : ℝ) / ((G.dist (ys[i]) v : ℝ) + 1) := by
      have hcast : ∀ f : Fin (ys ++ [x]).length → ℝ,
          ∏ i : Fin (ys ++ [x]).length, f i =
            ∏ i : Fin (n + 1), f (i.cast hlen.symm) := fun f ↦
        Fintype.prod_equiv (finCongr hlen) _ _ fun _ ↦ rfl
      rw [hcast, prod_fin_succ, mul_comm]
      congr 1
      · simp [hget_last]
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [hget_lt i]
    have hsum_all :
        (∑ i : Fin (ys ++ [x]).length,
          (∏ j ∈ Finset.Ioi i,
            (G.dist ((ys ++ [x])[j]) v : ℝ) / ((G.dist ((ys ++ [x])[j]) v : ℝ) + 1)) *
            ((w ((ys ++ [x])[i]) : ℝ) / ((G.dist ((ys ++ [x])[i]) v : ℝ) + 1))) =
        ((G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1)) *
          (∑ i : Fin n,
            (∏ j ∈ Finset.Ioi i, (G.dist (ys[j]) v : ℝ) / ((G.dist (ys[j]) v : ℝ) + 1)) *
              ((w (ys[i]) : ℝ) / ((G.dist (ys[i]) v : ℝ) + 1))) +
          (w x : ℝ) / ((G.dist x v : ℝ) + 1) := by
      have hcast : ∀ f : Fin (ys ++ [x]).length → ℝ,
          ∑ i : Fin (ys ++ [x]).length, f i =
            ∑ i : Fin (n + 1), f (i.cast hlen.symm) := fun f ↦
        Fintype.sum_equiv (finCongr hlen) _ _ fun _ ↦ rfl
      rw [hcast, sum_fin_succ]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hIoi : Finset.Ioi ((i.castSucc).cast hlen.symm) =
            (insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb)).map
              (finCongr hlen.symm).toEmbedding := by
          ext k
          simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_insert,
            Fin.castSuccEmb_apply, Equiv.toEmbedding_apply]
          constructor
          · intro hk
            induction hkc : k.cast hlen using Fin.lastCases with
            | last =>
              refine ⟨Fin.last n, Or.inl rfl, ?_⟩
              ext
              have hval := congr_arg Fin.val hkc
              simpa using hval.symm
            | cast j =>
              refine ⟨j.castSucc, Or.inr ⟨j, ?_, rfl⟩, ?_⟩
              · have hlt : (i.castSucc : Fin (n + 1)) < j.castSucc := by
                  rw [← hkc, Fin.lt_def]
                  simpa [Fin.lt_def] using hk
                exact Fin.castSucc_lt_castSucc_iff.mp hlt
              · ext
                have hval := congr_arg Fin.val hkc
                simpa using hval.symm
          · rintro ⟨m, rfl | ⟨j, hj, rfl⟩, rfl⟩
            · exact Fin.castSucc_lt_last i
            · exact Fin.castSucc_lt_castSucc_iff.mpr hj
        rw [hIoi, Finset.prod_map]
        have hnotMem : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by simp
        rw [Finset.prod_insert hnotMem, Finset.prod_map]
        simp only [Equiv.toEmbedding_apply, finCongr_apply, Fin.castSuccEmb_apply]
        have hlast : (ys ++ [x])[(Fin.last n).cast hlen.symm] = x := by simp [hget_last]
        have hi_eq : (ys ++ [x])[(i.castSucc).cast hlen.symm] = ys[i] := hget_lt i
        have hprod_eq :
            ∏ j ∈ Finset.Ioi i,
              (G.dist ((ys ++ [x])[(j.castSucc).cast hlen.symm]) v : ℝ) /
                ((G.dist ((ys ++ [x])[(j.castSucc).cast hlen.symm]) v : ℝ) + 1) =
            ∏ j ∈ Finset.Ioi i,
              (G.dist (ys[j]) v : ℝ) / ((G.dist (ys[j]) v : ℝ) + 1) :=
          Finset.prod_congr rfl fun j _ ↦ by
            have hj_eq : (ys ++ [x])[(j.castSucc).cast hlen.symm] = ys[j] := hget_lt j
            simp [hj_eq]
        rw [hlast, hi_eq, hprod_eq]
        ring
      · have hIoi : Finset.Ioi ((Fin.last n).cast hlen.symm) = ∅ := by
          ext k
          simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt, Fin.le_def]
          have hk : k.1 < n + 1 := hlen ▸ k.2
          simp only [Fin.val_cast, Fin.val_last]
          omega
        have hlast : (ys ++ [x])[(Fin.last n).cast hlen.symm] = x := by simp [hget_last]
        simp [hIoi, hlast]
    rw [hprod_all, hsum_all]
    ring

lemma lt_pathTargetFun_singleton_of_lt (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x : V) {a : ℝ} (ha : a < w x) :
    a < pathTargetFun G v w [x] a := by
  rw [pathTargetFun_singleton]
  have hden : 0 < (G.dist x v : ℝ) + 1 := by positivity
  linarith [div_pos (sub_pos.mpr ha) hden]

lemma pathTargetFun_singleton_lt_of_lt (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x : V) {a : ℝ} (ha : (w x : ℝ) < a) :
    pathTargetFun G v w [x] a < a := by
  rw [pathTargetFun_singleton]
  have hden : 0 < (G.dist x v : ℝ) + 1 := by positivity
  have hneg : ((w x : ℝ) - a) / ((G.dist x v : ℝ) + 1) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr ha) hden
  linarith

lemma pathTargetFun_singleton_eq_of_eq (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x : V) {a : ℝ} (ha : (w x : ℝ) = a) :
    pathTargetFun G v w [x] a = a := by
  simp [pathTargetFun_singleton, ha]

lemma le_pathTargetFun_singleton_of_le (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x : V) {a : ℝ} (ha : a ≤ w x) :
    a ≤ pathTargetFun G v w [x] a := by
  rcases eq_or_lt_of_le ha with h | h
  · exact (pathTargetFun_singleton_eq_of_eq G v w x h.symm).ge
  · exact (lt_pathTargetFun_singleton_of_lt G v w x h).le

lemma pathTargetFun_singleton_le_of_le (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x : V) {a : ℝ} (ha : (w x : ℝ) ≤ a) :
    pathTargetFun G v w [x] a ≤ a := by
  rcases eq_or_lt_of_le ha with h | h
  · exact (pathTargetFun_singleton_eq_of_eq G v w x h).le
  · exact (pathTargetFun_singleton_lt_of_lt G v w x h).le

lemma pathTargetFun_singleton_le_weight_of_le (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x : V) {a : ℝ} (ha : a ≤ w x) :
    pathTargetFun G v w [x] a ≤ w x := by
  rw [pathTargetFun_singleton_eq]
  have hden : ((G.dist x v : ℝ) + 1) ≠ 0 := by positivity
  have hcoeff : 0 ≤ (G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1) := by positivity
  have h1 : ((G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1)) * (w x : ℝ) +
      (w x : ℝ) / ((G.dist x v : ℝ) + 1) = (w x : ℝ) := by
    field_simp
  nlinarith

/-- Monotonicity of `pathTargetFun G v w xs` in `a` on any graph `G`. -/
lemma monotone_pathTargetFun (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (xs : List V) :
    Monotone (fun a ↦ pathTargetFun G v w xs a) := by
  induction xs with
  | nil => exact monotone_id
  | cons x xs ih =>
    intro a b hab
    change pathTargetFun G v w xs (pathTargetFun G v w [x] a) ≤
      pathTargetFun G v w xs (pathTargetFun G v w [x] b)
    refine ih ?_
    rw [pathTargetFun_singleton_eq, pathTargetFun_singleton_eq]
    have hcoeff : 0 ≤ (G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1) := by positivity
    nlinarith

lemma le_pathTargetFun_of_forall_le (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) {a : ℝ} (h : ∀ x ∈ xs, a ≤ w x) :
    a ≤ pathTargetFun G v w xs a := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    change a ≤ pathTargetFun G v w xs (pathTargetFun G v w [x] a)
    have hx : a ≤ pathTargetFun G v w [x] a :=
      le_pathTargetFun_singleton_of_le G v w x (h x List.mem_cons_self)
    exact (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)).trans
      (monotone_pathTargetFun G v w xs hx)

lemma pathTargetFun_le_of_forall_le (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (xs : List V) {a : ℝ} (h : ∀ x ∈ xs, (w x : ℝ) ≤ a) :
    pathTargetFun G v w xs a ≤ a := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    change pathTargetFun G v w xs (pathTargetFun G v w [x] a) ≤ a
    have hx : pathTargetFun G v w [x] a ≤ a :=
      pathTargetFun_singleton_le_of_le G v w x (h x List.mem_cons_self)
    exact (monotone_pathTargetFun G v w xs hx).trans
      (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-- Single-vertex strict monotonicity: on a connected graph `G`,
`f_{(x); w}(a)` is strictly increasing in `a` for every `x ≠ v`. -/
theorem strictMono_pathTargetFun_singleton {G : SimpleGraph V} (hG : Connected G)
    (v : V) (w : V → ℝ≥0) {x : V} (hx : x ≠ v) :
    StrictMono (fun a ↦ pathTargetFun G v w [x] a) := by
  intro a b hab
  dsimp only
  rw [pathTargetFun_singleton_eq, pathTargetFun_singleton_eq]
  have hd : 0 < G.dist x v := (hG x v).pos_dist_of_ne hx
  have hcoeff : 0 < (G.dist x v : ℝ) / ((G.dist x v : ℝ) + 1) := by positivity
  nlinarith

/-- Strict monotonicity of `pathTargetFun G v w xs` in `a` when `G` is connected and `v ∉ xs`. -/
theorem strictMono_pathTargetFun {G : SimpleGraph V} (hG : Connected G)
    (v : V) (w : V → ℝ≥0) {xs : List V} (hxs : ∀ x ∈ xs, x ≠ v) :
    StrictMono (fun a ↦ pathTargetFun G v w xs a) := by
  induction xs with
  | nil => exact strictMono_id
  | cons x xs ih =>
    intro a b hab
    change pathTargetFun G v w xs (pathTargetFun G v w [x] a) <
      pathTargetFun G v w xs (pathTargetFun G v w [x] b)
    exact ih (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
      (strictMono_pathTargetFun_singleton hG v w (hxs x List.mem_cons_self) hab)

/-- Adjacent transposition order: for vertices `x₁, x₂` on a graph `G`,
$f_{(x_1, x_2); w}(a) \le f_{(x_2, x_1); w}(a)$ if and only if $w(x_2) \le w(x_1)$. -/
theorem pathTargetFun_pair_le_swap_iff (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (x₁ x₂ : V) (a : ℝ) :
    pathTargetFun G v w [x₁, x₂] a ≤ pathTargetFun G v w [x₂, x₁] a ↔ w x₂ ≤ w x₁ := by
  rw [pathTargetFun_cons, pathTargetFun_singleton_eq, pathTargetFun_singleton_eq,
    pathTargetFun_cons, pathTargetFun_singleton_eq, pathTargetFun_singleton_eq]
  set d₁ : ℝ := (G.dist x₁ v : ℝ) + 1
  set d₂ : ℝ := (G.dist x₂ v : ℝ) + 1
  have hd₁ : 0 < d₁ := by positivity
  have hd₂ : 0 < d₂ := by positivity
  have hd₁_ne : d₁ ≠ 0 := hd₁.ne'
  have hd₂_ne : d₂ ≠ 0 := hd₂.ne'
  have hdiff :
      ((G.dist x₂ v : ℝ) / d₂) * (((G.dist x₁ v : ℝ) / d₁) * a + (w x₁ : ℝ) / d₁) +
        (w x₂ : ℝ) / d₂ -
      (((G.dist x₁ v : ℝ) / d₁) * (((G.dist x₂ v : ℝ) / d₂) * a + (w x₂ : ℝ) / d₂) +
        (w x₁ : ℝ) / d₁) =
      ((w x₂ : ℝ) - (w x₁ : ℝ)) / (d₁ * d₂) := by
    have hr₁ : (G.dist x₁ v : ℝ) = d₁ - 1 := by simp [d₁]
    have hr₂ : (G.dist x₂ v : ℝ) = d₂ - 1 := by simp [d₂]
    rw [hr₁, hr₂]
    field_simp
    ring
  rw [← sub_nonpos, hdiff, div_nonpos_iff]
  constructor
  · rintro (⟨_, hden⟩ | ⟨hnum, _⟩)
    · linarith [mul_pos hd₁ hd₂]
    · have hle : (w x₂ : ℝ) ≤ (w x₁ : ℝ) := sub_nonpos.mp hnum
      exact_mod_cast hle
  · intro hw
    right
    have hle : (w x₂ : ℝ) ≤ (w x₁ : ℝ) := by exact_mod_cast hw
    exact ⟨sub_nonpos.mpr hle, (mul_pos hd₁ hd₂).le⟩

/-- Equality case of `\label{lem-order}`: if `w x₁ = w x₂`, then `x₁` and `x₂` commute in
`pathTargetFun`. -/
lemma pathTargetFun_pair_eq_swap_of_weight_eq (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {x₁ x₂ : V} (hw : w x₁ = w x₂) (a : ℝ) :
    pathTargetFun G v w [x₁, x₂] a = pathTargetFun G v w [x₂, x₁] a :=
  le_antisymm
    ((pathTargetFun_pair_le_swap_iff G v w x₁ x₂ a).mpr hw.ge)
    ((pathTargetFun_pair_le_swap_iff G v w x₂ x₁ a).mpr hw.le)

/-- Two-vertex edge-averaging contraction (`\label{lem:key-proof2}`, `lines 556–563`):
if `x, y` are adjacent in `G` (`|d_G(v, x) - d_G(v, y)| ≤ 1`) and `w x ≤ w y`, then averaging `w`
on `{x, y}` does not increase `f_{(x, y); w}(a)`. -/
lemma pathTargetFun_pair_shareOn_le_of_adj (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {x y : V} (hadj : G.Adj x y) (hw : w x ≤ w y) (a : ℝ) :
    pathTargetFun G v (shareOn {x, y} w) [x, y] a ≤ pathTargetFun G v w [x, y] a := by
  have hxy : x ≠ y := hadj.ne
  rw [pathTargetFun_cons, pathTargetFun_singleton_eq, pathTargetFun_singleton_eq,
    pathTargetFun_cons, pathTargetFun_singleton_eq, pathTargetFun_singleton_eq,
    shareOn_pair_left hxy, shareOn_pair_right hxy]
  push_cast
  set d : ℝ := (G.dist x v : ℝ) + 1
  set d' : ℝ := (G.dist y v : ℝ) + 1
  have hd : 0 < d := by positivity
  have hd' : 0 < d' := by positivity
  have hd_ne : d ≠ 0 := hd.ne'
  have hd'_ne : d' ≠ 0 := hd'.ne'
  have h1 : G.dist v y ≤ G.dist v x + 1 := by
    by_cases hvx : Reachable G v x
    · obtain ⟨p, hp⟩ := hvx.exists_walk_length_eq_dist
      have hle := G.dist_le (p.append hadj.toWalk)
      rw [Walk.length_append] at hle
      have hlen1 : hadj.toWalk.length = 1 := rfl
      omega
    · have hnvy : ¬ Reachable G v y := fun hvy ↦ hvx (hvy.trans hadj.symm.reachable)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hnvy]
      omega
  have h2 : G.dist x v = G.dist v x := SimpleGraph.dist_comm
  have h3 : G.dist y v = G.dist v y := SimpleGraph.dist_comm
  rw [← h2, ← h3] at h1
  have h4 : (G.dist y v : ℝ) ≤ (G.dist x v : ℝ) + 1 := by exact_mod_cast h1
  have hdd' : 0 ≤ d - d' + 1 := by linarith
  have hw_le : (w x : ℝ) ≤ (w y : ℝ) := by exact_mod_cast hw
  have hnum : 0 ≤ (d - d' + 1) * ((w y : ℝ) - (w x : ℝ)) :=
    mul_nonneg hdd' (sub_nonneg.mpr hw_le)
  have hid :
      ((G.dist y v : ℝ) / d') * (((G.dist x v : ℝ) / d) * a + (w x : ℝ) / d) +
        (w y : ℝ) / d' -
      (((G.dist y v : ℝ) / d') *
          (((G.dist x v : ℝ) / d) * a + (((w x : ℝ) + (w y : ℝ)) / 2) / d) +
        (((w x : ℝ) + (w y : ℝ)) / 2) / d') =
      ((d - d' + 1) * ((w y : ℝ) - (w x : ℝ))) / (2 * d * d') := by
    have hr1 : (G.dist x v : ℝ) = d - 1 := by dsimp [d]; ring
    have hr2 : (G.dist y v : ℝ) = d' - 1 := by dsimp [d']; ring
    rw [hr1, hr2]
    field_simp
    ring
  rw [← sub_nonneg, hid]
  exact div_nonneg hnum (by positivity)

private lemma pathTargetFun_le_of_sublist_sorted (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {zs ws : List V} (hsub : zs.Sublist ws) (hws : ws.Pairwise (fun x y ↦ w x ≤ w y))
    {a : ℝ} (ha : ∀ x ∈ ws, a ≤ (w x : ℝ)) :
    pathTargetFun G v w zs a ≤ pathTargetFun G v w ws a := by
  induction hsub generalizing a with
  | slnil => exact le_rfl
  | @cons zs' ws' x _ ih =>
    rw [List.pairwise_cons] at hws
    have hxa : a ≤ (w x : ℝ) := ha x List.mem_cons_self
    have hx_step : a ≤ pathTargetFun G v w [x] a :=
      le_pathTargetFun_singleton_of_le G v w x hxa
    change pathTargetFun G v w zs' a ≤ pathTargetFun G v w ws' (pathTargetFun G v w [x] a)
    exact (ih hws.2 fun y hy ↦ ha y (List.mem_cons_of_mem x hy)).trans
      (monotone_pathTargetFun G v w ws' hx_step)
  | @cons_cons zs' ws' x _ ih =>
    rw [List.pairwise_cons] at hws
    have hxa : a ≤ (w x : ℝ) := ha x List.mem_cons_self
    have hx_le_w : pathTargetFun G v w [x] a ≤ (w x : ℝ) :=
      pathTargetFun_singleton_le_weight_of_le G v w x hxa
    have ha' : ∀ y ∈ ws', pathTargetFun G v w [x] a ≤ (w y : ℝ) := fun y hy ↦
      hx_le_w.trans (by exact_mod_cast hws.1 y hy)
    change pathTargetFun G v w zs' (pathTargetFun G v w [x] a) ≤
      pathTargetFun G v w ws' (pathTargetFun G v w [x] a)
    exact ih hws.2 ha'

private lemma pathTargetFun_append_cons_eq_cons_append_of_forall_weight_eq
    (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (ys₁ : List V) (x : V) (ys₂ : List V)
    (heq : ∀ u ∈ ys₁, w u = w x) (a : ℝ) :
    pathTargetFun G v w (ys₁ ++ x :: ys₂) a =
      pathTargetFun G v w (x :: (ys₁ ++ ys₂)) a := by
  induction ys₁ generalizing a with
  | nil => rfl
  | cons u ys₁ ih =>
    have hux : w u = w x := heq u List.mem_cons_self
    calc
      pathTargetFun G v w ((u :: ys₁) ++ x :: ys₂) a
        = pathTargetFun G v w (ys₁ ++ x :: ys₂) (pathTargetFun G v w [u] a) := rfl
      _ = pathTargetFun G v w (x :: (ys₁ ++ ys₂)) (pathTargetFun G v w [u] a) :=
          ih (fun z hz ↦ heq z (List.mem_cons_of_mem u hz)) _
      _ = pathTargetFun G v w (ys₁ ++ ys₂) (pathTargetFun G v w [u, x] a) := rfl
      _ = pathTargetFun G v w (ys₁ ++ ys₂) (pathTargetFun G v w [x, u] a) := by
          rw [pathTargetFun_pair_eq_swap_of_weight_eq G v w hux a]
      _ = pathTargetFun G v w (x :: ((u :: ys₁) ++ ys₂)) a := rfl

/-- Two sorted permutations of the same list yield equal values of `pathTargetFun`. -/
lemma pathTargetFun_eq_of_pairwise_perm (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {xs ys : List V} (hperm : xs.Perm ys)
    (hxs : xs.Pairwise (fun x y ↦ w x ≤ w y)) (hys : ys.Pairwise (fun x y ↦ w x ≤ w y))
    (a : ℝ) :
    pathTargetFun G v w xs a = pathTargetFun G v w ys a := by
  induction xs generalizing ys a with
  | nil =>
    rw [hperm.nil_eq]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    have hx_mem : x ∈ ys := hperm.mem_iff.mp (List.mem_cons_self : x ∈ x :: xs)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hx_mem
    have hperm' : xs.Perm (ys₁ ++ ys₂) :=
      (List.perm_cons x).mp (hperm.trans List.perm_middle)
    have hys_sub : (ys₁ ++ ys₂).Pairwise (fun u z ↦ w u ≤ w z) :=
      hys.sublist (List.Sublist.append (List.Sublist.refl ys₁) (List.sublist_cons_self x ys₂))
    have heq : ∀ u ∈ ys₁, w u = w x := by
      intro u hu
      have hu_xs : u ∈ xs := hperm'.mem_iff.mpr (List.mem_append_left ys₂ hu)
      have hxu : w x ≤ w u := hxs.1 u hu_xs
      have hux : w u ≤ w x := (List.pairwise_append.mp hys).2.2 u hu x List.mem_cons_self
      exact le_antisymm hux hxu
    rw [pathTargetFun_append_cons_eq_cons_append_of_forall_weight_eq G v w ys₁ x ys₂ heq a]
    exact ih hperm' hxs.2 hys_sub (pathTargetFun G v w [x] a)

private noncomputable def listInvCount (w : V → ℝ≥0) : List V → ℕ
  | [] => 0
  | x :: xs => (xs.countP fun y ↦ decide (w y < w x)) + listInvCount w xs

private lemma exists_sorted_perm_ge (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (ys : List V) (a : ℝ) :
    ∃ zs : List V, zs.Perm ys ∧ zs.Pairwise (fun x y ↦ w x ≤ w y) ∧
      pathTargetFun G v w ys a ≤ pathTargetFun G v w zs a := by
  classical
  have hstep : ∀ (xs : List V), ¬ xs.Pairwise (fun x y ↦ w x ≤ w y) →
      ∃ xs' : List V, xs'.Perm xs ∧ listInvCount w xs' < listInvCount w xs ∧
        ∀ b : ℝ, pathTargetFun G v w xs b ≤ pathTargetFun G v w xs' b := by
    intro xs hnot
    induction xs with
    | nil => exact False.elim (hnot List.Pairwise.nil)
    | cons x xs ih =>
      rw [List.pairwise_cons] at hnot
      by_cases hxs : xs.Pairwise (fun u z ↦ w u ≤ w z)
      · have hex : ∃ y ∈ xs, ¬ w x ≤ w y := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hall, hxs⟩
        rcases hex with ⟨y, hy, hxy⟩
        rw [not_le] at hxy
        have hy_head : ∃ z zs, xs = z :: zs ∧ w z < w x := by
          cases xs with
          | nil => simp at hy
          | cons z zs =>
            refine ⟨z, zs, rfl, ?_⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hxy
            · rw [List.pairwise_cons] at hxs
              exact lt_of_le_of_lt (hxs.1 y hy') hxy
        rcases hy_head with ⟨z, zs, rfl, hzx⟩
        refine ⟨z :: x :: zs, (List.Perm.swap z x zs).symm, ?_, ?_⟩
        · simp only [listInvCount, List.countP_cons, decide_eq_true_eq]
          have hnot_xz : ¬ w x < w z := not_lt.mpr hzx.le
          have hcnt_le : (zs.countP fun u ↦ decide (w u < w z)) ≤
              zs.countP fun u ↦ decide (w u < w x) :=
            List.countP_mono_left fun u _ hu ↦ by
              simp only [decide_eq_true_eq] at hu ⊢
              exact lt_trans hu hzx
          simp only [hzx, hnot_xz, ↓reduceIte]
          omega
        · intro b
          change pathTargetFun G v w zs (pathTargetFun G v w [x, z] b) ≤
            pathTargetFun G v w zs (pathTargetFun G v w [z, x] b)
          exact monotone_pathTargetFun G v w zs
            ((pathTargetFun_pair_le_swap_iff G v w x z b).mpr hzx.le)
      · obtain ⟨xs', hperm', hlt', hle'⟩ := ih hxs
        refine ⟨x :: xs', hperm'.cons x, ?_, ?_⟩
        · have hcnt_eq : (xs'.countP fun y ↦ decide (w y < w x)) =
              xs.countP fun y ↦ decide (w y < w x) := hperm'.countP_eq _
          simp only [listInvCount, hcnt_eq]
          omega
        · intro b
          change pathTargetFun G v w xs (pathTargetFun G v w [x] b) ≤
            pathTargetFun G v w xs' (pathTargetFun G v w [x] b)
          exact hle' (pathTargetFun G v w [x] b)
  suffices h : ∀ k : ℕ, ∀ xs : List V, listInvCount w xs ≤ k →
      ∃ zs : List V, zs.Perm xs ∧ zs.Pairwise (fun x y ↦ w x ≤ w y) ∧
        pathTargetFun G v w xs a ≤ pathTargetFun G v w zs a from
    h (listInvCount w ys) ys le_rfl
  intro k
  induction k with
  | zero =>
    intro xs hk
    by_cases hxs : xs.Pairwise (fun x y ↦ w x ≤ w y)
    · exact ⟨xs, List.Perm.refl _, hxs, le_rfl⟩
    · obtain ⟨_, _, hlt, _⟩ := hstep xs hxs
      omega
  | succ k ih =>
    intro xs hk
    by_cases hxs : xs.Pairwise (fun x y ↦ w x ≤ w y)
    · exact ⟨xs, List.Perm.refl _, hxs, le_rfl⟩
    · obtain ⟨xs', hperm', hlt', hle'⟩ := hstep xs hxs
      obtain ⟨zs, hperm'', hzs, hle''⟩ := ih xs' (by omega)
      exact ⟨zs, hperm''.trans hperm', hzs, (hle' a).trans hle''⟩

private lemma sorted_split_lt_ge (w : V → ℝ≥0) (a : ℝ) {zs : List V}
    (hzs : zs.Pairwise (fun x y ↦ w x ≤ w y)) :
    zs = (zs.filter fun x ↦ decide ((w x : ℝ) < a)) ++
      (zs.filter fun x ↦ decide (a ≤ (w x : ℝ))) := by
  induction zs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.pairwise_cons] at hzs
    by_cases hxa : (w x : ℝ) < a
    · have hnot : ¬ a ≤ (w x : ℝ) := not_le.mpr hxa
      simp only [List.filter_cons, decide_eq_true hxa, decide_eq_false hnot, ↓reduceIte,
        Bool.false_eq_true, List.cons_append]
      congr 1
      exact ih hzs.2
    · have hge : a ≤ (w x : ℝ) := not_lt.mp hxa
      have hall_ge : ∀ y ∈ xs, a ≤ (w y : ℝ) := fun y hy ↦
        hge.trans (by exact_mod_cast hzs.1 y hy)
      have hf1 : (xs.filter fun y ↦ decide ((w y : ℝ) < a)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [not_lt.mpr (hall_ge y hy)]
      have hf2 : (xs.filter fun y ↦ decide (a ≤ (w y : ℝ))) = xs :=
        List.filter_eq_self.mpr fun y hy ↦ by simp [hall_ge y hy]
      simp [hxa, hge, hf1, hf2]

end Cascade

/-! ### 2. Enumerations of $V(G) \setminus \{v\}$ and Optimization over Permutations -/

section Enumerations

variable {V : Type*}

/-- Subtype of vertices distinct from `v`, representing $V(G) \setminus \{v\}$. -/
abbrev OtherVerts (V : Type*) (v : V) : Type _ := {x : V // x ≠ v}

lemma card_otherVerts [Fintype V] (v : V) [Fintype (OtherVerts V v)] :
    Fintype.card (OtherVerts V v) = Fintype.card V - 1 := by
  classical
  have h := Fintype.card_subtype_compl (p := fun x : V ↦ x = v)
  simp [h]

/-- Suffix list `(x_i, ..., x_{m-1})` of an enumeration `σ : Fin m ≃ OtherVerts V v` starting at
index `i : Fin (m + 1)` (with `enumSuffix σ (Fin.last m) = []`). -/
def enumSuffix {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) : List V :=
  ((List.finRange m).drop i.1).map (fun j ↦ (σ j).1)

lemma enumSuffix_def {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) :
    enumSuffix σ i = ((List.finRange m).drop i.1).map (fun j ↦ (σ j).1) := rfl

@[simp]
lemma enumSuffix_last {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) :
    enumSuffix σ (Fin.last m) = [] := by
  simp [enumSuffix]

lemma enumSuffix_castSucc {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin m) :
    enumSuffix σ i.castSucc = (σ i).1 :: enumSuffix σ i.succ := by
  simp only [enumSuffix, Fin.val_castSucc, Fin.val_succ]
  rw [← List.getElem_cons_drop (by simp)]
  simp

lemma nodup_enumSuffix {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) :
    (enumSuffix σ i).Nodup := by
  refine (List.Pairwise.sublist (List.drop_sublist i.1 (List.finRange m))
    (List.nodup_finRange m)).map _ ?_
  intro j₁ j₂ h heq
  exact h (σ.injective (Subtype.ext heq))

lemma mem_enumSuffix_iff {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1))
    {x : V} :
    x ∈ enumSuffix σ i ↔ ∃ j : Fin m, i.1 ≤ j.1 ∧ (σ j).1 = x := by
  simp only [enumSuffix, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, ?_, rfl⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hj
    simp only [List.getElem_drop, List.getElem_finRange] at hget
    have hj_val : j.1 = i.1 + idx := congr_arg Fin.val hget.symm
    omega
  · rintro ⟨j, hij, rfl⟩
    refine ⟨j, ?_, rfl⟩
    refine List.mem_iff_getElem.mpr ⟨j.1 - i.1, ?_, ?_⟩
    · simp only [List.length_drop, List.length_finRange]; omega
    · simp only [List.getElem_drop, List.getElem_finRange]
      ext; simp; omega

lemma mem_enumSuffix_ne {v : V} {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1))
    {x : V} (hx : x ∈ enumSuffix σ i) : x ≠ v := by
  obtain ⟨j, _, rfl⟩ := (mem_enumSuffix_iff σ i).mp hx
  exact (σ j).2

lemma pairwise_enumSuffix_of_monotone {v : V} {m : ℕ} (w : V → ℝ≥0)
    (σ : Fin m ≃ OtherVerts V v) (hmono : Monotone (fun j ↦ w (σ j).1)) (i : Fin (m + 1)) :
    (enumSuffix σ i).Pairwise (fun x y ↦ w x ≤ w y) := by
  refine (List.Pairwise.sublist (List.drop_sublist i.1 (List.finRange m))
    (List.pairwise_lt_finRange m)).map (fun j ↦ (σ j).1) ?_
  intro j₁ j₂ hlt
  exact hmono hlt.le

/-- The suffix value $\phi_{i, w}(\sigma, a) = f_{(x_i, \dots, x_{n-1}); w}(a)$ for an enumeration
`σ : Fin m ≃ OtherVerts V v` and index `i : Fin (m + 1)`. -/
noncomputable def phiAt (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) (a : ℝ) : ℝ :=
  pathTargetFun G v w (enumSuffix σ i) a

lemma phiAt_def (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) (a : ℝ) :
    phiAt G v w σ i a = pathTargetFun G v w (enumSuffix σ i) a := rfl

@[simp]
lemma phiAt_last (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (a : ℝ) :
    phiAt G v w σ (Fin.last m) a = a := by
  simp [phiAt]

lemma phiAt_castSucc (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin m) (a : ℝ) :
    phiAt G v w σ i.castSucc a = phiAt G v w σ i.succ (pathTargetFun G v w [(σ i).1] a) := by
  rw [phiAt_def, enumSuffix_castSucc, pathTargetFun_cons, phiAt_def]

/-- Suffix strict monotonicity: on a connected graph `G`,
`a ↦ φ_{i, w}(σ, a)` is strictly increasing for every enumeration `σ` and every index `i`. -/
theorem strictMono_phiAt {G : SimpleGraph V} (hG : Connected G) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) :
    StrictMono (fun a ↦ phiAt G v w σ i a) :=
  strictMono_pathTargetFun hG v w fun _ hx ↦ mem_enumSuffix_ne σ i hx

lemma monotone_phiAt (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) :
    Monotone (fun a ↦ phiAt G v w σ i a) :=
  monotone_pathTargetFun G v w (enumSuffix σ i)

/-- The enumeration maximum $\phi_{\sigma; w}(a) = \max_{i \in [n]} \phi_{i, w}(\sigma, a)$. -/
noncomputable def phiEnumMax (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (a : ℝ) : ℝ :=
  (Finset.univ.image (fun i : Fin (m + 1) ↦ phiAt G v w σ i a)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

lemma phiAt_le_phiEnumMax (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (i : Fin (m + 1)) (a : ℝ) :
    phiAt G v w σ i a ≤ phiEnumMax G v w σ a :=
  Finset.le_max' (Finset.univ.image (fun j : Fin (m + 1) ↦ phiAt G v w σ j a))
    (phiAt G v w σ i a) (Finset.mem_image_of_mem _ (Finset.mem_univ i))

lemma phiEnumMax_le_iff (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (a b : ℝ) :
    phiEnumMax G v w σ a ≤ b ↔ ∀ i : Fin (m + 1), phiAt G v w σ i a ≤ b := by
  simp [phiEnumMax]

/-- The global permutation maximum $\phi_w(a) = \max_{\sigma} \phi_{\sigma; w}(a)$ over all
enumerations $\sigma$ of $V(G) \setminus \{v\}$ for a finite vertex type `V`. -/
noncomputable def phiMax [Fintype V] (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (a : ℝ) : ℝ := by
  classical
  let _ : Fintype (OtherVerts V v) := Subtype.fintype _
  have hne : (Finset.univ : Finset (Fin (Fintype.card V - 1) ≃ OtherVerts V v)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨Fintype.equivOfCardEq (by simp)⟩
  exact (Finset.univ.image
    (fun σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v ↦ phiEnumMax G v w σ a)).max'
    (Finset.image_nonempty.mpr hne)

lemma phiEnumMax_le_phiMax [Fintype V] (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v) (a : ℝ) :
    phiEnumMax G v w σ a ≤ phiMax G v w a := by
  classical
  exact Finset.le_max'
    (Finset.univ.image
      (fun τ : Fin (Fintype.card V - 1) ≃ OtherVerts V v ↦ phiEnumMax G v w τ a))
    (phiEnumMax G v w σ a) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))

lemma phiAt_le_phiMax [Fintype V] (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v)
    (i : Fin (Fintype.card V - 1 + 1)) (a : ℝ) :
    phiAt G v w σ i a ≤ phiMax G v w a :=
  (phiAt_le_phiEnumMax G v w σ i a).trans (phiEnumMax_le_phiMax G v w σ a)

lemma phiMax_le_iff [Fintype V] (G : SimpleGraph V) (v : V) (w : V → ℝ≥0) (a b : ℝ) :
    phiMax G v w a ≤ b ↔
      ∀ σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v, phiEnumMax G v w σ a ≤ b := by
  classical
  simp [phiMax]

/-- Fixed-enumeration cutoff identity: if `w (σ j).1 ≤ a` for `j < ℓ` and
`a ≤ w (σ j).1` for `ℓ ≤ j`, then `phiEnumMax G v w σ a = phiAt G v w σ ℓ a`. -/
theorem phiEnumMax_eq_phiAt (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    {m : ℕ} (σ : Fin m ≃ OtherVerts V v) (a : ℝ) (ℓ : Fin (m + 1))
    (hleft : ∀ j : Fin m, j.1 < ℓ.1 → (w (σ j).1 : ℝ) ≤ a)
    (hright : ∀ j : Fin m, ℓ.1 ≤ j.1 → a ≤ (w (σ j).1 : ℝ)) :
    phiEnumMax G v w σ a = phiAt G v w σ ℓ a := by
  apply le_antisymm
  · rw [phiEnumMax_le_iff]
    intro i
    by_cases hil : i.1 ≤ ℓ.1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hil
      induction k generalizing i with
      | zero =>
        have hi_eq : i = ℓ := Fin.ext (by omega)
        subst hi_eq; exact le_rfl
      | succ k ih =>
        have hi_lt : i.1 < m := by omega
        let i₀ : Fin m := ⟨i.1, hi_lt⟩
        have hi₀_val : i₀.1 = i.1 := rfl
        have hcast : i₀.castSucc = i := Fin.ext rfl
        have hstep : pathTargetFun G v w [(σ i₀).1] a ≤ a :=
          pathTargetFun_singleton_le_of_le G v w (σ i₀).1 (hleft i₀ (by omega))
        have h1 : phiAt G v w σ i a ≤ phiAt G v w σ i₀.succ a := by
          rw [← hcast, phiAt_castSucc]
          exact monotone_phiAt G v w σ i₀.succ hstep
        have h1' : i₀.succ.1 ≤ ℓ.1 := by simp [i₀]; omega
        have h2' : ℓ.1 = i₀.succ.1 + k := by simp [i₀]; omega
        exact h1.trans (ih i₀.succ h1' h2')
    · push Not at hil
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hil)
      induction k generalizing i with
      | zero =>
        have hi_lt : ℓ.1 < m := by have := i.2; omega
        let j₀ : Fin m := ⟨ℓ.1, hi_lt⟩
        have hj₀_cast : j₀.castSucc = ℓ := Fin.ext rfl
        have hj₀_succ : j₀.succ = i := Fin.ext (by simp [j₀]; omega)
        have hstep : a ≤ pathTargetFun G v w [(σ j₀).1] a :=
          le_pathTargetFun_singleton_of_le G v w (σ j₀).1 (hright j₀ le_rfl)
        rw [← hj₀_succ, ← hj₀_cast, phiAt_castSucc]
        exact monotone_phiAt G v w σ j₀.succ hstep
      | succ k ih =>
        have hi_pos : 0 < i.1 := by have := i.2; omega
        have hi_prev_lt : i.1 - 1 < m := by omega
        let j₀ : Fin m := ⟨i.1 - 1, hi_prev_lt⟩
        have hj₀_val : j₀.1 = i.1 - 1 := rfl
        have hj₀_cast : j₀.castSucc.1 = i.1 - 1 := rfl
        have hsucc : j₀.succ = i := Fin.ext (by simp [j₀]; omega)
        have hstep : a ≤ pathTargetFun G v w [(σ j₀).1] a :=
          le_pathTargetFun_singleton_of_le G v w (σ j₀).1 (hright j₀ (by omega))
        have h1 : phiAt G v w σ i a ≤ phiAt G v w σ j₀.castSucc a := by
          rw [← hsucc, phiAt_castSucc]
          exact monotone_phiAt G v w σ j₀.succ hstep
        have h1' : ℓ.1 < j₀.castSucc.1 := by omega
        have h2' : j₀.castSucc.1 = ℓ.1 + 1 + k := by omega
        exact h1.trans (ih j₀.castSucc h1' h2')
  · exact phiAt_le_phiEnumMax G v w σ ℓ a

/-- Sorted-enumeration optimality: if `σ` enumerates $V \setminus \{v\}$ in
non-decreasing order of `w`, with `w(x_j) ≤ a` for `j < ℓ` and `w(x_j) ≥ a` for `j ≥ ℓ`, then
$\phi_w(a) = \phi_{\ell, w}(\sigma, a)$. -/
theorem phiMax_eq_phiAt_of_monotone [Fintype V] (G : SimpleGraph V) (v : V) (w : V → ℝ≥0)
    (σ : Fin (Fintype.card V - 1) ≃ OtherVerts V v) (a : ℝ)
    (hmono : Monotone (fun j ↦ w (σ j).1))
    (ℓ : Fin (Fintype.card V - 1 + 1))
    (hleft : ∀ j : Fin (Fintype.card V - 1), j.1 < ℓ.1 → (w (σ j).1 : ℝ) ≤ a)
    (hright : ∀ j : Fin (Fintype.card V - 1), ℓ.1 ≤ j.1 → a ≤ (w (σ j).1 : ℝ)) :
    phiMax G v w a = phiAt G v w σ ℓ a := by
  classical
  apply le_antisymm
  · rw [phiMax_le_iff]
    intro σ'
    rw [phiEnumMax_le_iff]
    intro i
    obtain ⟨zs, hperm, hzs_sorted, hle_sort⟩ :=
      exists_sorted_perm_ge G v w (enumSuffix σ' i) a
    let zs₁ := zs.filter fun x ↦ decide ((w x : ℝ) < a)
    let zs₂ := zs.filter fun x ↦ decide (a ≤ (w x : ℝ))
    have hsplit : zs = zs₁ ++ zs₂ := sorted_split_lt_ge w a hzs_sorted
    have hzs₁_le : pathTargetFun G v w zs₁ a ≤ a := by
      refine pathTargetFun_le_of_forall_le G v w zs₁ fun x hx ↦ ?_
      simp only [zs₁, List.mem_filter, decide_eq_true_eq] at hx
      exact hx.2.le
    have hle_zs₂ : pathTargetFun G v w zs a ≤ pathTargetFun G v w zs₂ a := by
      rw [hsplit, pathTargetFun_append]
      exact monotone_pathTargetFun G v w zs₂ hzs₁_le
    let ws := enumSuffix σ ℓ
    let zs₃ := zs₂.filter (· ∈ ws)
    have hzs₂_nodup : zs₂.Nodup := (hperm.nodup_iff.mpr (nodup_enumSuffix σ' i)).filter _
    have hws_nodup : ws.Nodup := nodup_enumSuffix σ ℓ
    have hzs₂_sorted : zs₂.Pairwise (fun x y ↦ w x ≤ w y) := hzs_sorted.filter _
    have hws_sorted : ws.Pairwise (fun x y ↦ w x ≤ w y) :=
      pairwise_enumSuffix_of_monotone w σ hmono ℓ
    have hzs₂_eq_zs₃ : pathTargetFun G v w zs₂ a = pathTargetFun G v w zs₃ a := by
      have htie_all : ∀ x ∈ zs₂, x ∉ ws → (w x : ℝ) = a := by
        intro x hx hxw
        simp only [zs₂, List.mem_filter, decide_eq_true_eq] at hx
        have hmem_sf : x ∈ enumSuffix σ' i := hperm.mem_iff.mp hx.1
        have hxv : x ≠ v := mem_enumSuffix_ne σ' i hmem_sf
        let j := σ.symm ⟨x, hxv⟩
        have hjx : (σ j).1 = x := by simp [j]
        have hj_lt : j.1 < ℓ.1 := by
          by_contra hge_l
          push Not at hge_l
          exact hxw ((mem_enumSuffix_iff σ ℓ).mpr ⟨j, hge_l, hjx⟩)
        have hle_a : (w x : ℝ) ≤ a := hjx ▸ hleft j hj_lt
        exact le_antisymm hle_a hx.2
      have hge_all : ∀ x ∈ zs₂, a ≤ (w x : ℝ) := by
        intro x hx
        simp only [zs₂, List.mem_filter, decide_eq_true_eq] at hx
        exact hx.2
      have hdrop_eq : ∀ (l : List V),
          l.Pairwise (fun u z ↦ w u ≤ w z) →
          (∀ x ∈ l, a ≤ (w x : ℝ)) →
          (∀ x ∈ l, x ∉ ws → (w x : ℝ) = a) →
          pathTargetFun G v w l a = pathTargetFun G v w (l.filter (· ∈ ws)) a := by
        intro l hsort hge htie
        induction l with
        | nil => rfl
        | cons x l ih =>
          rw [List.pairwise_cons] at hsort
          have ih' := ih hsort.2 (fun y hy ↦ hge y (List.mem_cons_of_mem x hy))
            (fun y hy hyn ↦ htie y (List.mem_cons_of_mem x hy) hyn)
          by_cases hxw : x ∈ ws
          · simp only [List.filter_cons, hxw, decide_true, ↓reduceIte]
            rcases eq_or_lt_of_le (hge x List.mem_cons_self) with hxa | hxa
            · change pathTargetFun G v w l (pathTargetFun G v w [x] a) =
                pathTargetFun G v w (l.filter (· ∈ ws)) (pathTargetFun G v w [x] a)
              rw [pathTargetFun_singleton_eq_of_eq G v w x hxa.symm]
              exact ih'
            · have hfilter_self : l.filter (· ∈ ws) = l := by
                refine List.filter_eq_self.mpr fun y hy ↦ decide_eq_true ?_
                by_contra hyn
                have hya : (w y : ℝ) = a := htie y (List.mem_cons_of_mem x hy) hyn
                have hxy : (w x : ℝ) ≤ (w y : ℝ) := by exact_mod_cast hsort.1 y hy
                linarith
              rw [hfilter_self]
          · have hxa : (w x : ℝ) = a := htie x List.mem_cons_self hxw
            simp only [List.filter_cons, hxw, decide_false, Bool.false_eq_true, ↓reduceIte]
            change pathTargetFun G v w l (pathTargetFun G v w [x] a) =
              pathTargetFun G v w (l.filter (· ∈ ws)) a
            rw [pathTargetFun_singleton_eq_of_eq G v w x hxa]
            exact ih'
      exact hdrop_eq zs₂ hzs₂_sorted hge_all htie_all
    have hperm_sub : zs₃.Perm (ws.filter (· ∈ zs₂)) :=
      (List.perm_ext_iff_of_nodup (hzs₂_nodup.filter _) (hws_nodup.filter _)).mpr fun x ↦ by
        simp [and_comm]
    have hzs₃_eq_wsf : pathTargetFun G v w zs₃ a = pathTargetFun G v w (ws.filter (· ∈ zs₂)) a :=
      pathTargetFun_eq_of_pairwise_perm G v w hperm_sub
        (hzs₂_sorted.filter _) (hws_sorted.filter _) a
    have hwsf_le_ws : pathTargetFun G v w (ws.filter (· ∈ zs₂)) a ≤ pathTargetFun G v w ws a := by
      refine pathTargetFun_le_of_sublist_sorted G v w List.filter_sublist hws_sorted ?_
      intro x hx
      obtain ⟨j, hij, rfl⟩ := (mem_enumSuffix_iff σ ℓ).mp hx
      exact hright j hij
    calc
      phiAt G v w σ' i a
        = pathTargetFun G v w (enumSuffix σ' i) a := rfl
      _ ≤ pathTargetFun G v w zs a := hle_sort
      _ ≤ pathTargetFun G v w zs₂ a := hle_zs₂
      _ = pathTargetFun G v w zs₃ a := hzs₂_eq_zs₃
      _ = pathTargetFun G v w (ws.filter (· ∈ zs₂)) a := hzs₃_eq_wsf
      _ ≤ pathTargetFun G v w ws a := hwsf_le_ws
      _ = phiAt G v w σ ℓ a := rfl
  · exact phiAt_le_phiMax G v w σ ℓ a

end Enumerations

end Papers.arxiv_2405_15353
