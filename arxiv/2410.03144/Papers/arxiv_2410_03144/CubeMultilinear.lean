module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03144.CubePartition
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card

/-!
# Sub-Box Overlap Estimates, Alternating Signatures, and Multilinear Uniqueness

This module develops level-$k$ rectangular sub-box decompositions, bounded axis-cube overlap
multiplicity ($\le 3^m$), alternating signature preimage compatibility, and multilinear polynomial
uniqueness from box and hyperplane corners in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2410.03144».wordMap_cubeIFSMap_apply`,
  `Papers.«arxiv-2410.03144».cubeWordLeft`, `Papers.«arxiv-2410.03144».cubeWordRight`,
  `Papers.«arxiv-2410.03144».cubeWordRight_sub_left`,
  `Papers.«arxiv-2410.03144».image_wordMap_cubeIFSMap_cubeBox`,
  `Papers.«arxiv-2410.03144».disjoint_openSubBox_of_ne`:
  level-$k$ sub-box side lengths and pairwise disjoint open sub-box interiors.
- `Papers.«arxiv-2410.03144».card_words_inter_cubeBox_le_three_pow`,
  `Papers.«arxiv-2410.03144».ncard_words_inter_cubeBox_le_three_pow`:
  bounded cube-overlap multiplicity ($\le 3^m$) for axis cubes of side $|K|_0 \rho_0^k$.
- `Papers.«arxiv-2410.03144».IsAlternatingSignature`,
  `Papers.«arxiv-2410.03144».evenAlternatingSignature`,
  `Papers.«arxiv-2410.03144».oddAlternatingSignature`,
  `Papers.«arxiv-2410.03144».IsAlternatingSignature.exists_common_preimage_of_mem_inter`:
  alternating signatures and shared-face inverse branch compatibility.
- `Papers.«arxiv-2410.03144».multilinearFun`,
  `Papers.«arxiv-2410.03144».multilinearFun_eq_on_subspace_of_corners`,
  `Papers.«arxiv-2410.03144».multilinearFun_eq_of_eqOn_cubeCorners`,
  `Papers.«arxiv-2410.03144».multilinearFun_eq_on_coord_hyperplane_of_corners`,
  `Papers.«arxiv-2410.03144».exists_multilinearFun_eqOn_cubeCorners`:
  multilinear polynomials, Lagrange corner interpolation, and uniqueness on $\mathbb{R}^m$ and
  coordinate hyperplanes from corner values.

## Source correspondence

- `arXiv:2410.03144v1`, Section 3, Case 2 (`boxdimfifa.tex`, lines 262–296): alternating
  signatures $\varepsilon_{u, i_u}$ and multilinear polynomials
  $q_i(x) = \sum_{J \subseteq \{1,\dots,m\}} e_{i,J} \prod_{j \in J} x_j$.
- `arXiv:2410.03144v1`, Section 4, Theorem 4.2 and Corollary 4.1 (`boxdimfifa.tex`,
  lines 460–505): level-$k$ sub-box side lengths and the $3^m$ axis-cube overlap bound.

-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Set

section SubBoxOverlap

/-- Coordinate-wise factorization of the iterated word map:
$(l_w(x))_u = l_{u, w_u}(x_u)$ where $w_u = \mathrm{map}(\cdot\, u, w)$. -/
@[simp, grind =]
theorem wordMap_cubeIFSMap_apply {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G))
    (x : EuclideanSpace ℝ (Fin m)) (u : Fin m) :
    Dynamics.wordMap (cubeIFSMap G ε) w x u =
      Dynamics.wordMap (cubeCoordMap G ε u) (w.map (· u)) (x u) := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih]

/-- Recursive endpoint pair `(L, R)` of the 1D level-$k$ subinterval
$l_{u,v}([x_{u,0}, x_{u,n_u}])$ for a coordinate word $v \in \mathrm{Word}(\mathrm{Fin}(n_u))$. -/
noncomputable def cubeCoordWordBounds {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m) :
    Dynamics.Word (Fin (G.subdiv u)) → ℝ × ℝ
  | [] => (cubeLeftEndpoint G u, cubeRightEndpoint G u)
  | j :: v =>
    let p := cubeCoordWordBounds G ε u v
    if ε u j then (cubeCoordMap G ε u j p.2, cubeCoordMap G ε u j p.1)
    else (cubeCoordMap G ε u j p.1, cubeCoordMap G ε u j p.2)

/-- Left endpoint $L_{u,v}$ of the 1D subinterval $l_{u,v}([x_{u,0}, x_{u,n_u}])$. -/
noncomputable def cubeCoordWordLeft {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) : ℝ :=
  (cubeCoordWordBounds G ε u v).1

/-- Right endpoint $R_{u,v}$ of the 1D subinterval $l_{u,v}([x_{u,0}, x_{u,n_u}])$. -/
noncomputable def cubeCoordWordRight {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) : ℝ :=
  (cubeCoordWordBounds G ε u v).2

/-- Exact length formula $R_{u,v} - L_{u,v} = (\prod_{j \in v} r_{u,j})(x_{u,n_u} - x_{u,0})$. -/
theorem cubeCoordWordRight_sub_left {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) :
    cubeCoordWordRight G ε u v - cubeCoordWordLeft G ε u v =
      Dynamics.wordProd (cubeCoordRatio G u) v * cubeSideLength G u := by
  induction v with
  | nil =>
    rw [cubeCoordWordRight, cubeCoordWordLeft, cubeCoordWordBounds, cubeSideLength_def,
      Dynamics.wordProd_nil, one_mul]
  | cons j v ih =>
    by_cases hε : ε u j
    · simp only [cubeCoordWordRight, cubeCoordWordLeft, cubeCoordWordBounds, hε, ↓reduceIte,
        Dynamics.wordProd_cons]
      have hdiff : cubeCoordMap G ε u j (cubeCoordWordBounds G ε u v).1 -
          cubeCoordMap G ε u j (cubeCoordWordBounds G ε u v).2 =
          cubeCoordRatio G u j *
            ((cubeCoordWordBounds G ε u v).2 - (cubeCoordWordBounds G ε u v).1) := by
        rw [cubeCoordMap_sub]; simp only [hε, ↓reduceIte]; ring
      rw [hdiff]
      simpa only [cubeCoordWordRight, cubeCoordWordLeft, mul_assoc] using
        congr_arg (cubeCoordRatio G u j * ·) ih
    · simp only [cubeCoordWordRight, cubeCoordWordLeft, cubeCoordWordBounds, hε,
        Bool.false_eq_true, ↓reduceIte, Dynamics.wordProd_cons]
      have hdiff : cubeCoordMap G ε u j (cubeCoordWordBounds G ε u v).2 -
          cubeCoordMap G ε u j (cubeCoordWordBounds G ε u v).1 =
          cubeCoordRatio G u j *
            ((cubeCoordWordBounds G ε u v).2 - (cubeCoordWordBounds G ε u v).1) := by
        rw [cubeCoordMap_sub]; simp only [hε, Bool.false_eq_true, ↓reduceIte]
      rw [hdiff]
      simpa only [cubeCoordWordRight, cubeCoordWordLeft, mul_assoc] using
        congr_arg (cubeCoordRatio G u j * ·) ih

/-- Strict ordering $L_{u,v} < R_{u,v}$ of every 1D coordinate word subinterval. -/
theorem cubeCoordWordLeft_lt_right {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) :
    cubeCoordWordLeft G ε u v < cubeCoordWordRight G ε u v := by
  rw [← sub_pos, cubeCoordWordRight_sub_left]
  exact mul_pos (Dynamics.wordProd_pos (cubeCoordRatio_pos G u) v) (cubeSideLength_pos G u)

/-- Exact closed interval image $l_{u,v}([x_{u,0}, x_{u,n_u}]) = [L_{u,v}, R_{u,v}]$. -/
theorem image_wordMap_cubeCoordMap_Icc {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) :
    Dynamics.wordMap (cubeCoordMap G ε u) v '' Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) =
      Icc (cubeCoordWordLeft G ε u v) (cubeCoordWordRight G ε u v) := by
  induction v with
  | nil => simp [cubeCoordWordLeft, cubeCoordWordRight, cubeCoordWordBounds]
  | cons j v ih =>
    rw [Dynamics.wordMap_cons, image_comp, ih, image_cubeCoordMap_Icc_of_le G ε u j]
    by_cases hε : ε u j <;> simp [cubeCoordWordLeft, cubeCoordWordRight, cubeCoordWordBounds, hε]

/-- Exact open interval image $l_{u,v}((x_{u,0}, x_{u,n_u})) = (L_{u,v}, R_{u,v})$. -/
theorem image_wordMap_cubeCoordMap_Ioo {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) :
    Dynamics.wordMap (cubeCoordMap G ε u) v '' Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u) =
      Ioo (cubeCoordWordLeft G ε u v) (cubeCoordWordRight G ε u v) := by
  induction v with
  | nil => simp [cubeCoordWordLeft, cubeCoordWordRight, cubeCoordWordBounds]
  | cons j v ih =>
    rw [Dynamics.wordMap_cons, image_comp, ih, image_cubeCoordMap_Ioo_of_lt G ε u j]
    by_cases hε : ε u j <;> simp [cubeCoordWordLeft, cubeCoordWordRight, cubeCoordWordBounds, hε]

private lemma image_wordMap_cubeCoordMap_Ioo_subset {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    (v : Dynamics.Word (Fin (G.subdiv u))) :
    Dynamics.wordMap (cubeCoordMap G ε u) v '' Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u) ⊆
      Ioo (cubeLeftEndpoint G u) (cubeRightEndpoint G u) := by
  have hIcc : Dynamics.wordMap (cubeCoordMap G ε u) v ''
      Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) ⊆
      Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u) :=
    Dynamics.ifsCell_subset_of_mapsTo (fun j ↦ by
      rw [image_cubeCoordMap_Icc]
      exact Icc_subset_Icc (nodes_mem_Icc G u j.castSucc).1 (nodes_mem_Icc G u j.succ).2) v
  rw [image_wordMap_cubeCoordMap_Icc] at hIcc
  rw [image_wordMap_cubeCoordMap_Ioo]
  have hL := hIcc (left_mem_Icc.mpr (cubeCoordWordLeft_lt_right G ε u v).le)
  have hR := hIcc (right_mem_Icc.mpr (cubeCoordWordLeft_lt_right G ε u v).le)
  exact fun _ ht ↦ ⟨lt_of_le_of_lt hL.1 ht.1, lt_of_lt_of_le ht.2 hR.2⟩

/-- Distinct 1D coordinate words $v_1 \ne v_2$ of equal length yield disjoint open subintervals
$(L_{u,v_1}, R_{u,v_1}) \cap (L_{u,v_2}, R_{u,v_2}) = \emptyset$. -/
theorem disjoint_Ioo_cubeCoordWord_of_ne {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (u : Fin m)
    {v₁ v₂ : Dynamics.Word (Fin (G.subdiv u))} (hlen : v₁.length = v₂.length) (hne : v₁ ≠ v₂) :
    Disjoint (Ioo (cubeCoordWordLeft G ε u v₁) (cubeCoordWordRight G ε u v₁))
      (Ioo (cubeCoordWordLeft G ε u v₂) (cubeCoordWordRight G ε u v₂)) := by
  induction v₁ generalizing v₂ with
  | nil =>
    cases v₂ with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | cons j₁ v₁ ih =>
    cases v₂ with
    | nil => simp at hlen
    | cons j₂ v₂ =>
      rw [← image_wordMap_cubeCoordMap_Ioo G ε u (j₁ :: v₁),
        ← image_wordMap_cubeCoordMap_Ioo G ε u (j₂ :: v₂),
        Dynamics.wordMap_cons, Dynamics.wordMap_cons, image_comp, image_comp]
      by_cases hj : j₁ = j₂
      · subst hj
        have hv_ne : v₁ ≠ v₂ := fun h ↦ hne (congr_arg (j₁ :: ·) h)
        have hd := ih (Nat.succ.inj hlen) hv_ne
        rw [← image_wordMap_cubeCoordMap_Ioo G ε u v₁,
          ← image_wordMap_cubeCoordMap_Ioo G ε u v₂] at hd
        rw [Set.disjoint_left] at hd ⊢
        rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
        exact hd ht₁ (injective_cubeCoordMap G ε u j₁ heq.symm ▸ ht₂)
      · refine Disjoint.mono
          (image_mono (image_wordMap_cubeCoordMap_Ioo_subset G ε u v₁))
          (image_mono (image_wordMap_cubeCoordMap_Ioo_subset G ε u v₂)) ?_
        rw [image_cubeCoordMap_Ioo, image_cubeCoordMap_Ioo, Set.disjoint_left]
        intro s hs₁ hs₂
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · linarith [(G.strictMono_nodes u).monotone (Fin.succ_le_castSucc_iff.mpr hlt),
            hs₁.2, hs₂.1]
        · linarith [(G.strictMono_nodes u).monotone (Fin.succ_le_castSucc_iff.mpr hgt),
            hs₁.1, hs₂.2]

/-- Left coordinate endpoint $L_{w,u}$ of the $m$-dimensional sub-box $l_w(K)$ along axis $u$. -/
noncomputable def cubeWordLeft {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G)) (u : Fin m) :
    ℝ :=
  cubeCoordWordLeft G ε u (w.map (· u))

/-- Right coordinate endpoint $R_{w,u}$ of the $m$-dimensional sub-box $l_w(K)$ along axis $u$. -/
noncomputable def cubeWordRight {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G)) (u : Fin m) :
    ℝ :=
  cubeCoordWordRight G ε u (w.map (· u))

/-- Exact side-length formula $R_{w,u} - L_{w,u} =
(\prod_{i \in w} r_{u, i_u})(x_{u,n_u} - x_{u,0})$ for the level-$|w|$ sub-box $l_w(K)$. -/
theorem cubeWordRight_sub_left {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G)) (u : Fin m) :
    cubeWordRight G ε w u - cubeWordLeft G ε w u =
      Dynamics.wordProd (fun i : CubeIndex G ↦ cubeCoordRatio G u (i u)) w *
        cubeSideLength G u := by
  rw [cubeWordRight, cubeWordLeft, cubeCoordWordRight_sub_left, Dynamics.wordProd_def,
    Dynamics.wordProd_def, List.map_map]
  rfl

/-- Strict endpoint inequality $L_{w,u} < R_{w,u}$ along each axis $u$. -/
theorem cubeWordLeft_lt_right {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G)) (u : Fin m) :
    cubeWordLeft G ε w u < cubeWordRight G ε w u := by
  rw [cubeWordLeft, cubeWordRight]
  exact cubeCoordWordLeft_lt_right G ε u (w.map (· u))

/-- Level-$|w|$ sub-box formula: $l_w(K) = \prod_{u=1}^m [L_{w,u}, R_{w,u}]$. -/
theorem image_wordMap_cubeIFSMap_cubeBox {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) (w : Dynamics.Word (CubeIndex G)) :
    Dynamics.wordMap (cubeIFSMap G ε) w '' cubeBox G =
      {y | ∀ u : Fin m, y u ∈ Icc (cubeWordLeft G ε w u) (cubeWordRight G ε w u)} := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ u
    rw [wordMap_cubeIFSMap_apply, cubeWordLeft, cubeWordRight,
      ← image_wordMap_cubeCoordMap_Icc G ε u (w.map (· u))]
    exact mem_image_of_mem _ (hx u)
  · intro hy
    have hex : ∀ u : Fin m, ∃ t ∈ Icc (cubeLeftEndpoint G u) (cubeRightEndpoint G u),
        Dynamics.wordMap (cubeCoordMap G ε u) (w.map (· u)) t = y u := fun u ↦ by
      rw [← Set.mem_image, image_wordMap_cubeCoordMap_Icc]; exact hy u
    choose x hx hmap using hex
    exact ⟨WithLp.toLp 2 x, hx, by ext u; rw [wordMap_cubeIFSMap_apply]; exact hmap u⟩

private lemma eq_of_map_coord_eq {m : ℕ} {G : CubeGrid m}
    {w₁ w₂ : Dynamics.Word (CubeIndex G)} (hlen : w₁.length = w₂.length)
    (hmap : ∀ u : Fin m, w₁.map (· u) = w₂.map (· u)) :
    w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons i₁ w₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons i₂ w₂ =>
      have hi : i₁ = i₂ := funext fun u ↦ (List.cons.inj (hmap u)).1
      have hw : w₁ = w₂ := ih (Nat.succ.inj hlen) fun u ↦ (List.cons.inj (hmap u)).2
      rw [hi, hw]

/-- Distinct words $w_1 \ne w_2$ of equal length yield level-$k$ sub-boxes with disjoint open
interiors $\prod_{u=1}^m (L_{w_1,u}, R_{w_1,u}) \cap \prod_{u=1}^m (L_{w_2,u}, R_{w_2,u}) =
\emptyset$. -/
theorem disjoint_openSubBox_of_ne {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {w₁ w₂ : Dynamics.Word (CubeIndex G)} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint
      {y : EuclideanSpace ℝ (Fin m) |
        ∀ u : Fin m, y u ∈ Ioo (cubeWordLeft G ε w₁ u) (cubeWordRight G ε w₁ u)}
      {y : EuclideanSpace ℝ (Fin m) |
        ∀ u : Fin m, y u ∈ Ioo (cubeWordLeft G ε w₂ u) (cubeWordRight G ε w₂ u)} := by
  obtain ⟨u, hu_ne⟩ : ∃ u : Fin m, w₁.map (· u) ≠ w₂.map (· u) := by
    by_contra hall
    push Not at hall
    exact hne (eq_of_map_coord_eq hlen hall)
  have hd := disjoint_Ioo_cubeCoordWord_of_ne G ε u (by simp [hlen]) hu_ne
  rw [Set.disjoint_left] at hd ⊢
  exact fun y hy₁ hy₂ ↦ hd (hy₁ u) (hy₂ u)

/-! ### 1D three-interval lemma and $3^m$ axis-cube overlap bound -/

private lemma card_le_three_of_disjoint_Ioo_inter_Icc {α : Type*}
    (T : Finset α) (L R : α → ℝ) (a : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hlen : ∀ v ∈ T, δ ≤ R v - L v)
    (hdisj : (T : Set α).Pairwise fun v₁ v₂ ↦ Disjoint (Ioo (L v₁) (R v₁)) (Ioo (L v₂) (R v₂)))
    (hinter : ∀ v ∈ T, (Icc a (a + δ) ∩ Icc (L v) (R v)).Nonempty) :
    T.card ≤ 3 := by
  classical
  have _ := hδ
  let T₁ := T.filter fun v ↦ R v ≤ a + δ / 2
  let T₂ := T.filter fun v ↦ a + δ / 2 < R v ∧ L v < a + δ / 2
  let T₃ := T.filter fun v ↦ a + δ / 2 ≤ L v
  have hcov : T ⊆ T₁ ∪ T₂ ∪ T₃ := fun v hv ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, T₁, T₂, T₃]
    by_cases hR : R v ≤ a + δ / 2
    · exact Or.inl (Or.inl ⟨hv, hR⟩)
    · by_cases hL : a + δ / 2 ≤ L v
      · exact Or.inr ⟨hv, hL⟩
      · exact Or.inl (Or.inr ⟨hv, lt_of_not_ge hR, lt_of_not_ge hL⟩)
  have h1 : T₁.card ≤ 1 := Finset.card_le_one_iff.mpr fun {v₁ v₂} hv₁ hv₂ ↦ by
    simp only [Finset.mem_filter, T₁] at hv₁ hv₂
    by_contra hne
    rcases hinter v₁ hv₁.1 with ⟨x₁, hx₁a, hx₁v⟩
    rcases hinter v₂ hv₂.1 with ⟨x₂, hx₂a, hx₂v⟩
    have hl₁ := hlen v₁ hv₁.1
    have hl₂ := hlen v₂ hv₂.1
    have h1_lt : L v₁ < a := by linarith [hv₁.2]
    have h2_lt : L v₂ < a := by linarith [hv₂.2]
    have hlt_mm : max (L v₁) (L v₂) < min (R v₁) (R v₂) := by
      refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
      · linarith [hx₁a.1, hx₁v.2]
      · linarith [hx₂a.1, hx₂v.2]
      · linarith [hx₁a.1, hx₁v.2]
      · linarith [hx₂a.1, hx₂v.2]
    set m₀ := (max (L v₁) (L v₂) + min (R v₁) (R v₂)) / 2
    have hm1 : m₀ ∈ Ioo (L v₁) (R v₁) :=
      ⟨by dsimp [m₀]; linarith [le_max_left (L v₁) (L v₂)],
        by dsimp [m₀]; linarith [min_le_left (R v₁) (R v₂)]⟩
    have hm2 : m₀ ∈ Ioo (L v₂) (R v₂) :=
      ⟨by dsimp [m₀]; linarith [le_max_right (L v₁) (L v₂)],
        by dsimp [m₀]; linarith [min_le_right (R v₁) (R v₂)]⟩
    exact Set.disjoint_left.mp (hdisj hv₁.1 hv₂.1 hne) hm1 hm2
  have h2 : T₂.card ≤ 1 := Finset.card_le_one_iff.mpr fun {v₁ v₂} hv₁ hv₂ ↦ by
    simp only [Finset.mem_filter, T₂] at hv₁ hv₂
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hv₁.1 hv₂.1 hne) ⟨hv₁.2.2, hv₁.2.1⟩ ⟨hv₂.2.2, hv₂.2.1⟩
  have h3 : T₃.card ≤ 1 := Finset.card_le_one_iff.mpr fun {v₁ v₂} hv₁ hv₂ ↦ by
    simp only [Finset.mem_filter, T₃] at hv₁ hv₂
    by_contra hne
    rcases hinter v₁ hv₁.1 with ⟨x₁, hx₁a, hx₁v⟩
    rcases hinter v₂ hv₂.1 with ⟨x₂, hx₂a, hx₂v⟩
    have hl₁ := hlen v₁ hv₁.1
    have hl₂ := hlen v₂ hv₂.1
    have h1_gt : a + δ < R v₁ := by linarith [hv₁.2]
    have h2_gt : a + δ < R v₂ := by linarith [hv₂.2]
    have hlt_mm : max (L v₁) (L v₂) < min (R v₁) (R v₂) := by
      refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
      · linarith [hx₁a.2, hx₁v.1]
      · linarith [hx₁a.2, hx₁v.1, h2_gt]
      · linarith [hx₂a.2, hx₂v.1, h1_gt]
      · linarith [hx₂a.2, hx₂v.1]
    set m₀ := (max (L v₁) (L v₂) + min (R v₁) (R v₂)) / 2
    have hm1 : m₀ ∈ Ioo (L v₁) (R v₁) :=
      ⟨by dsimp [m₀]; linarith [le_max_left (L v₁) (L v₂)],
        by dsimp [m₀]; linarith [min_le_left (R v₁) (R v₂)]⟩
    have hm2 : m₀ ∈ Ioo (L v₂) (R v₂) :=
      ⟨by dsimp [m₀]; linarith [le_max_right (L v₁) (L v₂)],
        by dsimp [m₀]; linarith [min_le_right (R v₁) (R v₂)]⟩
    exact Set.disjoint_left.mp (hdisj hv₁.1 hv₂.1 hne) hm1 hm2
  calc T.card
      ≤ (T₁ ∪ T₂ ∪ T₃).card := Finset.card_le_card hcov
    _ ≤ (T₁ ∪ T₂).card + T₃.card := Finset.card_union_le _ _
    _ ≤ T₁.card + T₂.card + T₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 := by omega
    _ = 3 := rfl

/-- **Cube overlap bound**: if $0 < \rho_0$ and $\rho_0 \le r_{u, i_u}$ for all $i \in \mathcal{N}$
and $u \in \mathrm{Fin}\,m$, then for every level $k \in \mathbb{N}$ and corner position
$a : \mathrm{Fin}\,m \to \mathbb{R}$, at most $3^m$ words $w$ of length $k$ have level-$k$ sub-box
$l_w(K)$ intersecting $\prod_{u=1}^m [a_u, a_u + |K|_0 \rho_0^k]$. -/
theorem card_words_inter_cubeBox_le_three_pow {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hr : ∀ (i : CubeIndex G) (u : Fin m), ρ₀ ≤ cubeCoordRatio G u (i u))
    (k : ℕ) (a : Fin m → ℝ) (S : Finset (Dynamics.Word (CubeIndex G)))
    (hS_len : S ⊆ Dynamics.wordsOfLengthFinset (CubeIndex G) k)
    (hS_inter : ∀ w ∈ S,
      ({x : EuclideanSpace ℝ (Fin m) |
          ∀ u : Fin m, x u ∈ Icc (a u) (a u + cubeMinSide G * ρ₀ ^ k)} ∩
        Dynamics.wordMap (cubeIFSMap G ε) w '' cubeBox G).Nonempty) :
    S.card ≤ 3 ^ m := by
  have hρk : 0 < ρ₀ ^ k := pow_pos hρ₀ k
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hcard : (Dynamics.wordsOfLengthFinset (CubeIndex G) k).card = 1 := by
      rw [Dynamics.card_wordsOfLengthFinset, card_cubeIndex]; simp
    exact (Finset.card_le_card hS_len).trans (by omega)
  · classical
    set δ := cubeMinSide G * ρ₀ ^ k
    have hδ : 0 < δ := mul_pos (cubeMinSide_pos G hm_pos) hρk
    let proj : ∀ u : Fin m, Dynamics.Word (CubeIndex G) → Dynamics.Word (Fin (G.subdiv u)) :=
      fun u w ↦ w.map (· u)
    let T : ∀ u : Fin m, Finset (Dynamics.Word (Fin (G.subdiv u))) := fun u ↦ S.image (proj u)
    have hT_card : ∀ u : Fin m, (T u).card ≤ 3 := by
      intro u
      have hi₀ : ∀ j : Fin (G.subdiv u), ρ₀ ≤ cubeCoordRatio G u j := fun j ↦ by
        let idx : CubeIndex G := fun v ↦
          if h : v = u then h ▸ j else Classical.choice (nonempty_cubeSubdiv G v)
        have hidx : idx u = j := by simp [idx]
        simpa [hidx] using hr idx u
      have hprod_ge : ∀ v : Dynamics.Word (Fin (G.subdiv u)),
          ρ₀ ^ v.length ≤ Dynamics.wordProd (cubeCoordRatio G u) v := fun v ↦ by
        induction v with
        | nil => simp
        | cons j v ih =>
          rw [List.length_cons, pow_succ', Dynamics.wordProd_cons]
          exact mul_le_mul (hi₀ j) ih (pow_nonneg hρ₀.le _) (cubeCoordRatio_pos G u j).le
      refine card_le_three_of_disjoint_Ioo_inter_Icc (T u)
        (cubeCoordWordLeft G ε u) (cubeCoordWordRight G ε u) (a u) hδ ?_ ?_ ?_
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        have hw_len : w.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_len hw)
        rw [cubeCoordWordRight_sub_left]
        calc δ = ρ₀ ^ (proj u w).length * cubeMinSide G := by simp [δ, proj, hw_len, mul_comm]
          _ ≤ Dynamics.wordProd (cubeCoordRatio G u) (proj u w) * cubeSideLength G u :=
            mul_le_mul (hprod_ge _) (cubeMinSide_le_cubeSideLength G u)
              (cubeMinSide_nonneg G)
              (Dynamics.wordProd_nonneg (fun j ↦ (cubeCoordRatio_pos G u j).le) _)
      · intro v₁ hv₁ v₂ hv₂ hne
        rcases Finset.mem_image.mp hv₁ with ⟨w₁, hw₁, rfl⟩
        rcases Finset.mem_image.mp hv₂ with ⟨w₂, hw₂, rfl⟩
        have hl₁ : w₁.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_len hw₁)
        have hl₂ : w₂.length = k := Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_len hw₂)
        exact disjoint_Ioo_cubeCoordWord_of_ne G ε u (by simp [proj, hl₁, hl₂]) hne
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
        rcases hS_inter w hw with ⟨x, hx_box, hx_cell⟩
        rw [image_wordMap_cubeIFSMap_cubeBox] at hx_cell
        exact ⟨x u, hx_box u, hx_cell u⟩
    let φ : Dynamics.Word (CubeIndex G) → ∀ u : Fin m, Dynamics.Word (Fin (G.subdiv u)) :=
      fun w u ↦ proj u w
    have hφ_maps : (S : Set (Dynamics.Word (CubeIndex G))).MapsTo φ
        (Fintype.piFinset T : Set (∀ u : Fin m, Dynamics.Word (Fin (G.subdiv u)))) :=
      fun w hw ↦ Fintype.mem_piFinset.mpr fun u ↦ Finset.mem_image_of_mem (proj u) hw
    have hφ_inj : Set.InjOn φ (S : Set (Dynamics.Word (CubeIndex G))) :=
      fun w₁ hw₁ w₂ hw₂ heq ↦ eq_of_map_coord_eq
        ((Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_len hw₁)).trans
          (Dynamics.mem_wordsOfLengthFinset_iff.mp (hS_len hw₂)).symm)
        (fun u ↦ congr_fun heq u)
    calc S.card
        ≤ (Fintype.piFinset T).card := Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
      _ = ∏ u : Fin m, (T u).card := Fintype.card_piFinset T
      _ ≤ ∏ _u : Fin m, 3 :=
        Finset.prod_le_prod fun u _ ↦ hT_card u
      _ = 3 ^ m := by simp

/-- Set-cardinality (`Set.ncard`) formulation of the $3^m$ cube overlap bound over
`Dynamics.wordsOfLength (CubeIndex G) k`. -/
theorem ncard_words_inter_cubeBox_le_three_pow {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hr : ∀ (i : CubeIndex G) (u : Fin m), ρ₀ ≤ cubeCoordRatio G u (i u))
    (k : ℕ) (a : Fin m → ℝ) :
    Set.ncard {w ∈ Dynamics.wordsOfLength (CubeIndex G) k |
      ({x : EuclideanSpace ℝ (Fin m) |
          ∀ u : Fin m, x u ∈ Icc (a u) (a u + cubeMinSide G * ρ₀ ^ k)} ∩
        Dynamics.wordMap (cubeIFSMap G ε) w '' cubeBox G).Nonempty} ≤ 3 ^ m := by
  classical
  let S := (Dynamics.wordsOfLengthFinset (CubeIndex G) k).filter fun w ↦
    ({x : EuclideanSpace ℝ (Fin m) |
        ∀ u : Fin m, x u ∈ Icc (a u) (a u + cubeMinSide G * ρ₀ ^ k)} ∩
      Dynamics.wordMap (cubeIFSMap G ε) w '' cubeBox G).Nonempty
  have hcoe : (S : Set (Dynamics.Word (CubeIndex G))) =
      {w ∈ Dynamics.wordsOfLength (CubeIndex G) k |
        ({x : EuclideanSpace ℝ (Fin m) |
            ∀ u : Fin m, x u ∈ Icc (a u) (a u + cubeMinSide G * ρ₀ ^ k)} ∩
          Dynamics.wordMap (cubeIFSMap G ε) w '' cubeBox G).Nonempty} := by
    ext w; simp [S]
  rw [← hcoe, Set.ncard_coe_finset]
  exact card_words_inter_cubeBox_le_three_pow G ε hρ₀ hr k a S
    (Finset.filter_subset _ _) (fun w hw ↦ (Finset.mem_filter.mp hw).2)

end SubBoxOverlap

section AlternatingSignaturesAndMultilinear

/-- A signature $\varepsilon : \forall u,\, \mathrm{Fin}(n_u) \to \mathrm{Bool}$ is alternating if
along each axis $u$ it equals $(0, 1, 0, 1, \dots)$ or $(1, 0, 1, 0, \dots)$. -/
def IsAlternatingSignature {m : ℕ} {G : CubeGrid m}
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool) : Prop :=
  ∀ u : Fin m,
    (∀ j : Fin (G.subdiv u), ε u j = decide (j.1 % 2 = 1)) ∨
    (∀ j : Fin (G.subdiv u), ε u j = decide (j.1 % 2 = 0))

@[simp, grind =]
lemma isAlternatingSignature_iff {m : ℕ} {G : CubeGrid m}
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} :
    IsAlternatingSignature ε ↔
      ∀ u : Fin m,
        (∀ j : Fin (G.subdiv u), ε u j = decide (j.1 % 2 = 1)) ∨
        (∀ j : Fin (G.subdiv u), ε u j = decide (j.1 % 2 = 0)) := Iff.rfl

/-- Canonical alternating signature $\varepsilon_u = (0, 1, 0, 1, \dots)$. -/
def evenAlternatingSignature {m : ℕ} (G : CubeGrid m) (u : Fin m)
    (j : Fin (G.subdiv u)) : Bool :=
  decide (j.1 % 2 = 1)

/-- Dual alternating signature $\varepsilon_u = (1, 0, 1, 0, \dots)$. -/
def oddAlternatingSignature {m : ℕ} (G : CubeGrid m) (u : Fin m)
    (j : Fin (G.subdiv u)) : Bool :=
  decide (j.1 % 2 = 0)

/-- `evenAlternatingSignature G` satisfies `IsAlternatingSignature`. -/
theorem isAlternatingSignature_even {m : ℕ} (G : CubeGrid m) :
    IsAlternatingSignature (evenAlternatingSignature G) :=
  fun _ ↦ Or.inl fun _ ↦ rfl

/-- `oddAlternatingSignature G` satisfies `IsAlternatingSignature`. -/
theorem isAlternatingSignature_odd {m : ℕ} (G : CubeGrid m) :
    IsAlternatingSignature (oddAlternatingSignature G) :=
  fun _ ↦ Or.inr fun _ ↦ rfl

/-- Adjacent subinterval indices $j_2 = j_1 + 1$ carry opposite bits under any alternating
signature. -/
theorem IsAlternatingSignature.succ_eq_not {m : ℕ} {G : CubeGrid m}
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    (u : Fin m) {j₁ j₂ : Fin (G.subdiv u)} (hsucc : j₂.1 = j₁.1 + 1) :
    ε u j₂ = !(ε u j₁) := by
  rcases hε u with hodd | heven
  · rw [hodd j₁, hodd j₂, hsucc]
    rcases Nat.mod_two_eq_zero_or_one j₁.1 with h0 | h1
    · simp [Nat.add_mod, h0]
    · simp [Nat.add_mod, h1]
  · rw [heven j₁, heven j₂, hsucc]
    rcases Nat.mod_two_eq_zero_or_one j₁.1 with h0 | h1
    · simp [Nat.add_mod, h0]
    · simp [Nat.add_mod, h1]

/-- Under an alternating signature, adjacent coordinate maps agree on the common preimage of
$x_{u, j_1 + 1} = x_{u, j_2}$, which is a box endpoint. -/
theorem IsAlternatingSignature.cubeCoordInvMap_shared_node {m : ℕ} {G : CubeGrid m}
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    (u : Fin m) {j₁ j₂ : Fin (G.subdiv u)} (hsucc : j₂.1 = j₁.1 + 1) :
    cubeCoordInvMap G ε u j₁ (G.nodes u j₁.succ) =
      cubeCoordInvMap G ε u j₂ (G.nodes u j₁.succ) ∧
    (cubeCoordInvMap G ε u j₁ (G.nodes u j₁.succ) = cubeLeftEndpoint G u ∨
      cubeCoordInvMap G ε u j₁ (G.nodes u j₁.succ) = cubeRightEndpoint G u) := by
  have hflip := hε.succ_eq_not u hsucc
  have hnode : G.nodes u j₁.succ = G.nodes u j₂.castSucc := by
    congr 1; ext; simp [hsucc]
  by_cases hb : ε u j₁
  · have hb₂ : ε u j₂ = false := by simp [hflip, hb]
    have h₁ : cubeCoordInvMap G ε u j₁ (G.nodes u j₁.succ) = cubeLeftEndpoint G u :=
      injective_cubeCoordMap G ε u j₁ (by simp [hb])
    have h₂ : cubeCoordInvMap G ε u j₂ (G.nodes u j₁.succ) = cubeLeftEndpoint G u :=
      injective_cubeCoordMap G ε u j₂ (by simp [hb₂, hnode])
    exact ⟨h₁.trans h₂.symm, Or.inl h₁⟩
  · have hb₁ : ε u j₁ = false := Bool.eq_false_iff.mpr hb
    have hb₂ : ε u j₂ = true := by simp [hflip, hb₁]
    have h₁ : cubeCoordInvMap G ε u j₁ (G.nodes u j₁.succ) = cubeRightEndpoint G u :=
      injective_cubeCoordMap G ε u j₁ (by simp [hb₁])
    have h₂ : cubeCoordInvMap G ε u j₂ (G.nodes u j₁.succ) = cubeRightEndpoint G u :=
      injective_cubeCoordMap G ε u j₂ (by simp [hb₂, hnode])
    exact ⟨h₁.trans h₂.symm, Or.inr h₁⟩

/-- Under an alternating signature, for any point $y \in l_{i_1}(K) \cap l_{i_2}(K)$, both
inverse branches yield the same preimage $x^* \in K$, with $x^*_u \in \{x_{u,0}, x_{u,n_u}\}$
whenever $i_{1,u} \ne i_{2,u}$. -/
theorem IsAlternatingSignature.exists_common_preimage_of_mem_inter {m : ℕ} {G : CubeGrid m}
    {ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool} (hε : IsAlternatingSignature ε)
    {i₁ i₂ : CubeIndex G} {y : EuclideanSpace ℝ (Fin m)}
    (hy₁ : y ∈ cubeIFSMap G ε i₁ '' cubeBox G)
    (hy₂ : y ∈ cubeIFSMap G ε i₂ '' cubeBox G) :
    cubeIFSInvMap G ε i₁ y = cubeIFSInvMap G ε i₂ y ∧
      cubeIFSInvMap G ε i₁ y ∈ cubeBox G ∧
      (∀ u : Fin m, i₁ u ≠ i₂ u →
        cubeIFSInvMap G ε i₁ y u = cubeLeftEndpoint G u ∨
        cubeIFSInvMap G ε i₁ y u = cubeRightEndpoint G u) := by
  have hx₁_mem : cubeIFSInvMap G ε i₁ y ∈ cubeBox G := by
    rcases hy₁ with ⟨x₁, hx₁, rfl⟩; simpa using hx₁
  rw [image_cubeIFSMap_cubeBox] at hy₁ hy₂
  have hcoord : ∀ u : Fin m,
      cubeCoordInvMap G ε u (i₁ u) (y u) = cubeCoordInvMap G ε u (i₂ u) (y u) ∧
      (i₁ u ≠ i₂ u →
        cubeCoordInvMap G ε u (i₁ u) (y u) = cubeLeftEndpoint G u ∨
        cubeCoordInvMap G ε u (i₁ u) (y u) = cubeRightEndpoint G u) := by
    intro u
    by_cases hij : i₁ u = i₂ u
    · exact ⟨by rw [hij], fun hne ↦ (hne hij).elim⟩
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := (G.strictMono_nodes u).monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        have hy_eq : y u = G.nodes u (i₁ u).succ := le_antisymm (hy₁ u).2 (hle.trans (hy₂ u).1)
        have hnode_eq : G.nodes u (i₁ u).succ = G.nodes u (i₂ u).castSucc :=
          le_antisymm hle (by linarith [(hy₁ u).2, (hy₂ u).1])
        have hsucc : (i₂ u).1 = (i₁ u).1 + 1 :=
          (congr_arg Fin.val ((G.strictMono_nodes u).injective hnode_eq)).symm
        rcases hε.cubeCoordInvMap_shared_node u hsucc with ⟨hinv, hend⟩
        exact ⟨by rw [hy_eq, hinv], fun _ ↦ by rwa [hy_eq]⟩
      · have hle := (G.strictMono_nodes u).monotone (Fin.succ_le_castSucc_iff.mpr hgt)
        have hy_eq : y u = G.nodes u (i₂ u).succ := le_antisymm (hy₂ u).2 (hle.trans (hy₁ u).1)
        have hnode_eq : G.nodes u (i₂ u).succ = G.nodes u (i₁ u).castSucc :=
          le_antisymm hle (by linarith [(hy₁ u).1, (hy₂ u).2])
        have hsucc : (i₁ u).1 = (i₂ u).1 + 1 :=
          (congr_arg Fin.val ((G.strictMono_nodes u).injective hnode_eq)).symm
        rcases hε.cubeCoordInvMap_shared_node u hsucc with ⟨hinv, hend⟩
        exact ⟨by rw [hy_eq, hinv.symm], fun _ ↦ by rwa [hy_eq, ← hinv]⟩
  exact ⟨by ext u; exact (hcoord u).1, hx₁_mem, fun u hne ↦ (hcoord u).2 hne⟩

/-- Multilinear polynomial $q(x) = \sum_{J \subseteq \mathrm{Fin}\,m} e_J \prod_{j \in J} x_j$ on
`EuclideanSpace ℝ (Fin m)`. -/
def multilinearFun {m : ℕ} (e : Finset (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ J : Finset (Fin m), e J * ∏ j ∈ J, x j

@[fun_prop]
lemma continuous_multilinearFun {m : ℕ} (e : Finset (Fin m) → ℝ) :
    Continuous (multilinearFun e) := by
  unfold multilinearFun
  fun_prop

lemma multilinearFun_add {m : ℕ} (e₁ e₂ : Finset (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    multilinearFun (fun J ↦ e₁ J + e₂ J) x = multilinearFun e₁ x + multilinearFun e₂ x := by
  simp only [multilinearFun, add_mul, Finset.sum_add_distrib]

lemma multilinearFun_sub {m : ℕ} (e₁ e₂ : Finset (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    multilinearFun (fun J ↦ e₁ J - e₂ J) x = multilinearFun e₁ x - multilinearFun e₂ x := by
  simp only [multilinearFun, sub_mul, Finset.sum_sub_distrib]

lemma multilinearFun_smul {m : ℕ} (c : ℝ) (e : Finset (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    multilinearFun (fun J ↦ c * e J) x = c * multilinearFun e x := by
  simp only [multilinearFun, mul_assoc, ← Finset.mul_sum]

/-- Updating coordinate $u_0$ of `x : EuclideanSpace ℝ (Fin m)` to value `t : ℝ`. -/
def updateCoord {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (u₀ : Fin m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (Function.update (fun u ↦ x u) u₀ t)

@[simp, grind =]
lemma updateCoord_same {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (u₀ : Fin m) (t : ℝ) :
    updateCoord x u₀ t u₀ = t := by simp [updateCoord]

@[simp, grind =]
lemma updateCoord_of_ne {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {u₀ u : Fin m}
    (h : u ≠ u₀) (t : ℝ) :
    updateCoord x u₀ t u = x u := by simp [updateCoord, h]

@[simp, grind =]
lemma updateCoord_self {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (u₀ : Fin m) :
    updateCoord x u₀ (x u₀) = x := by
  ext u; by_cases h : u = u₀ <;> simp [h]

/-- `multilinearFun e` is affine in each individual coordinate variable
$u_0 \in \mathrm{Fin}\,m$. -/
theorem multilinearFun_comb_updateCoord {m : ℕ} (e : Finset (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (u₀ : Fin m) (μ t₁ t₂ : ℝ) :
    multilinearFun e (updateCoord x u₀ ((1 - μ) * t₁ + μ * t₂)) =
      (1 - μ) * multilinearFun e (updateCoord x u₀ t₁) +
        μ * multilinearFun e (updateCoord x u₀ t₂) := by
  simp only [multilinearFun, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  by_cases hu : u₀ ∈ J
  · rw [← Finset.insert_erase hu]
    have hnot : u₀ ∉ J.erase u₀ := Finset.notMem_erase u₀ J
    have hprod : ∀ t : ℝ, (∏ j ∈ J.erase u₀, updateCoord x u₀ t j) =
        ∏ j ∈ J.erase u₀, x j := fun t ↦
      Finset.prod_congr rfl fun j hj ↦ updateCoord_of_ne x (Finset.ne_of_mem_erase hj) t
    simp only [Finset.prod_insert hnot, updateCoord_same, hprod]; ring
  · have hprod : ∀ t : ℝ, (∏ j ∈ J, updateCoord x u₀ t j) = ∏ j ∈ J, x j := fun t ↦
      Finset.prod_congr rfl fun j hj ↦
        updateCoord_of_ne x (fun h ↦ hu (by rwa [← h])) t
    simp only [hprod]; ring

/-- **Multilinear face-corner uniqueness**: if two multilinear polynomials agree on the corners of
any coordinate subspace $\{x \mid \forall u,\, P(u) \implies x_u = c_u\}$, then they agree on the
entire subspace. -/
theorem multilinearFun_eq_on_subspace_of_corners {m : ℕ} (G : CubeGrid m)
    (P : Fin m → Prop) (c : Fin m → ℝ) {e₁ e₂ : Finset (Fin m) → ℝ}
    (hcorn : ∀ y : EuclideanSpace ℝ (Fin m),
      (∀ u : Fin m, P u → y u = c u) →
      (∀ u : Fin m, ¬ P u → y u = cubeLeftEndpoint G u ∨ y u = cubeRightEndpoint G u) →
      multilinearFun e₁ y = multilinearFun e₂ y)
    {x : EuclideanSpace ℝ (Fin m)} (hx : ∀ u : Fin m, P u → x u = c u) :
    multilinearFun e₁ x = multilinearFun e₂ x := by
  classical
  let freeCoords : EuclideanSpace ℝ (Fin m) → Finset (Fin m) := fun z ↦
    Finset.univ.filter fun u ↦
      ¬ P u ∧ z u ≠ cubeLeftEndpoint G u ∧ z u ≠ cubeRightEndpoint G u
  suffices ∀ (n : ℕ) (z : EuclideanSpace ℝ (Fin m)),
      (freeCoords z).card = n → (∀ u : Fin m, P u → z u = c u) →
      multilinearFun e₁ z = multilinearFun e₂ z from
    this (freeCoords x).card x rfl hx
  intro n
  induction n with
  | zero =>
    intro z hcard hz
    refine hcorn z hz fun u hnotP ↦ ?_
    by_contra hneither
    push Not at hneither
    have hmem : u ∈ freeCoords z := by simp [freeCoords, hnotP, hneither.1, hneither.2]
    rw [Finset.card_eq_zero.mp hcard] at hmem
    exact Finset.notMem_empty u hmem
  | succ n ih =>
    intro z hcard hz
    obtain ⟨u₀, hu₀⟩ : (freeCoords z).Nonempty := Finset.card_pos.mp (by omega)
    have hu₀_prop : ¬ P u₀ ∧ z u₀ ≠ cubeLeftEndpoint G u₀ ∧ z u₀ ≠ cubeRightEndpoint G u₀ :=
      (Finset.mem_filter.mp hu₀).2
    let zL := updateCoord z u₀ (cubeLeftEndpoint G u₀)
    let zR := updateCoord z u₀ (cubeRightEndpoint G u₀)
    have hzL_P : ∀ u : Fin m, P u → zL u = c u := fun u hu ↦ by
      have hne : u ≠ u₀ := fun h ↦ hu₀_prop.1 (h ▸ hu)
      rw [updateCoord_of_ne z hne]; exact hz u hu
    have hzR_P : ∀ u : Fin m, P u → zR u = c u := fun u hu ↦ by
      have hne : u ≠ u₀ := fun h ↦ hu₀_prop.1 (h ▸ hu)
      rw [updateCoord_of_ne z hne]; exact hz u hu
    have hfree_L : freeCoords zL = (freeCoords z).erase u₀ := by
      ext u
      simp only [freeCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases h : u = u₀
      · subst h; simp [zL]
      · simp [zL, h]
    have hfree_R : freeCoords zR = (freeCoords z).erase u₀ := by
      ext u
      simp only [freeCoords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases h : u = u₀
      · subst h; simp [zR]
      · simp [zR, h]
    have heqL := ih zL (by rw [hfree_L, Finset.card_erase_of_mem hu₀, hcard]; rfl) hzL_P
    have heqR := ih zR (by rw [hfree_R, Finset.card_erase_of_mem hu₀, hcard]; rfl) hzR_P
    set μ := (z u₀ - cubeLeftEndpoint G u₀) / cubeSideLength G u₀
    have hcomb : (1 - μ) * cubeLeftEndpoint G u₀ + μ * cubeRightEndpoint G u₀ = z u₀ := by
      have hne := cubeSideLength_ne_zero G u₀
      dsimp [μ]; rw [cubeSideLength_def] at hne ⊢; field_simp; ring
    have hz_upd : updateCoord z u₀ ((1 - μ) * cubeLeftEndpoint G u₀ + μ * cubeRightEndpoint G u₀) =
        z := by rw [hcomb, updateCoord_self]
    calc multilinearFun e₁ z
        = multilinearFun e₁
            (updateCoord z u₀ ((1 - μ) * cubeLeftEndpoint G u₀ + μ * cubeRightEndpoint G u₀)) := by
          rw [hz_upd]
      _ = (1 - μ) * multilinearFun e₁ zL + μ * multilinearFun e₁ zR :=
          multilinearFun_comb_updateCoord e₁ z u₀ μ _ _
      _ = (1 - μ) * multilinearFun e₂ zL + μ * multilinearFun e₂ zR := by rw [heqL, heqR]
      _ = multilinearFun e₂
            (updateCoord z u₀ ((1 - μ) * cubeLeftEndpoint G u₀ + μ * cubeRightEndpoint G u₀)) :=
          (multilinearFun_comb_updateCoord e₂ z u₀ μ _ _).symm
      _ = multilinearFun e₂ z := by rw [hz_upd]

/-- **Multilinear uniqueness on $\mathbb{R}^m$ from box corners**: if two multilinear polynomials
agree on `cubeCorners G`, they agree identically on `EuclideanSpace ℝ (Fin m)`. -/
theorem multilinearFun_eq_of_eqOn_cubeCorners {m : ℕ} (G : CubeGrid m)
    {e₁ e₂ : Finset (Fin m) → ℝ}
    (h : Set.EqOn (multilinearFun e₁) (multilinearFun e₂) (cubeCorners G))
    (x : EuclideanSpace ℝ (Fin m)) :
    multilinearFun e₁ x = multilinearFun e₂ x :=
  multilinearFun_eq_on_subspace_of_corners G (fun _ ↦ False) (fun _ ↦ 0)
    (fun _ _ hy ↦ h fun u ↦ hy u False.elim) (fun _ hf ↦ hf.elim)

/-- **Multilinear uniqueness on a coordinate hyperplane**: if two multilinear polynomials agree at
all points $y$ with $y_j = c$ and $y_u \in \{x_{u,0}, x_{u,n_u}\}$ for every $u \ne j$, then they
agree at every $x \in \mathbb{R}^m$ with $x_j = c$. -/
theorem multilinearFun_eq_on_coord_hyperplane_of_corners {m : ℕ} (G : CubeGrid m)
    (j : Fin m) (c : ℝ) {e₁ e₂ : Finset (Fin m) → ℝ}
    (h : ∀ y : EuclideanSpace ℝ (Fin m), y j = c →
      (∀ u : Fin m, u ≠ j → y u = cubeLeftEndpoint G u ∨ y u = cubeRightEndpoint G u) →
      multilinearFun e₁ y = multilinearFun e₂ y)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x j = c) :
    multilinearFun e₁ x = multilinearFun e₂ x :=
  multilinearFun_eq_on_subspace_of_corners G (fun u ↦ u = j) (fun _ ↦ c)
    (fun y hy hnot ↦ h y (hy j rfl) hnot) (fun _ hu ↦ hu ▸ hx)

/-- Explicit Lagrange multilinear coefficient table interpolating $p$ on `cubeCorners G`. -/
noncomputable def multilinearInterpCoeffs {m : ℕ} (G : CubeGrid m)
    (p : EuclideanSpace ℝ (Fin m) → ℝ) (J : Finset (Fin m)) : ℝ :=
  ∑ b : Fin m → Bool,
    p (cubeCornerPoint G b) *
      ((∏ u ∈ J, if b u then 1 / cubeSideLength G u else -1 / cubeSideLength G u) *
        ∏ u ∈ Finset.univ \ J,
          if b u then -cubeLeftEndpoint G u / cubeSideLength G u
          else cubeRightEndpoint G u / cubeSideLength G u)

/-- Exact Lagrange multilinear interpolation on `cubeCorners G`. -/
theorem multilinearFun_multilinearInterpCoeffs_eq {m : ℕ} (G : CubeGrid m)
    (p : EuclideanSpace ℝ (Fin m) → ℝ) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ cubeCorners G) :
    multilinearFun (multilinearInterpCoeffs G p) x = p x := by
  rcases range_cubeCornerPoint G ▸ hx with ⟨b₀, rfl⟩
  rw [multilinearFun]
  simp only [multilinearInterpCoeffs, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hbasis : ∀ b : Fin m → Bool,
      (∑ J : Finset (Fin m),
        p (cubeCornerPoint G b) *
          ((∏ u ∈ J, if b u then 1 / cubeSideLength G u else -1 / cubeSideLength G u) *
            ∏ u ∈ Finset.univ \ J,
              if b u then -cubeLeftEndpoint G u / cubeSideLength G u
              else cubeRightEndpoint G u / cubeSideLength G u) *
          ∏ j ∈ J, cubeCornerPoint G b₀ j) =
      if b = b₀ then p (cubeCornerPoint G b₀) else 0 := by
    intro b
    let f : Fin m → ℝ := fun u ↦
      (if b u then 1 / cubeSideLength G u else -1 / cubeSideLength G u) * cubeCornerPoint G b₀ u
    let g : Fin m → ℝ := fun u ↦
      if b u then -cubeLeftEndpoint G u / cubeSideLength G u
      else cubeRightEndpoint G u / cubeSideLength G u
    have hpow : (Finset.univ : Finset (Finset (Fin m))) =
        (Finset.univ : Finset (Fin m)).powerset := by ext J; simp
    have hrew : (∑ J : Finset (Fin m),
        p (cubeCornerPoint G b) *
          ((∏ u ∈ J, if b u then 1 / cubeSideLength G u else -1 / cubeSideLength G u) *
            ∏ u ∈ Finset.univ \ J, g u) *
          ∏ j ∈ J, cubeCornerPoint G b₀ j) =
        p (cubeCornerPoint G b) *
          ∑ J ∈ (Finset.univ : Finset (Fin m)).powerset,
            (∏ u ∈ J, f u) * ∏ u ∈ Finset.univ \ J, g u := by
      rw [Finset.mul_sum, ← hpow]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hmul : (∏ u ∈ J, f u) =
          (∏ u ∈ J, if b u then 1 / cubeSideLength G u else -1 / cubeSideLength G u) *
            ∏ u ∈ J, cubeCornerPoint G b₀ u := Finset.prod_mul_distrib
      rw [hmul]; ring
    rw [hrew, ← Finset.prod_add f g Finset.univ]
    by_cases hbb : b = b₀
    · subst hbb
      have h1 : ∀ u : Fin m, f u + g u = 1 := fun u ↦ by
        have hne := cubeSideLength_ne_zero G u
        dsimp [f, g]; rw [cubeSideLength_def] at hne ⊢
        by_cases hbu : b u <;> simp [hbu] <;> field_simp <;> ring
      simp [h1]
    · obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin m, b u₀ ≠ b₀ u₀ := by
        by_contra hall; push Not at hall; exact hbb (funext hall)
      have h0 : f u₀ + g u₀ = 0 := by
        dsimp [f, g, cubeCornerPoint_apply]
        cases hb_val : b u₀ <;> cases hb₀_val : b₀ u₀
        · exact (hu₀ (hb_val.trans hb₀_val.symm)).elim
        · simp; ring
        · simp; ring
        · exact (hu₀ (hb_val.trans hb₀_val.symm)).elim
      rw [Finset.prod_eq_zero (Finset.mem_univ u₀) h0, mul_zero]
      simp [hbb]
  have hsum : (∑ b : Fin m → Bool,
      ∑ J : Finset (Fin m),
        p (cubeCornerPoint G b) *
          ((∏ u ∈ J, if b u then 1 / cubeSideLength G u else -1 / cubeSideLength G u) *
            ∏ u ∈ Finset.univ \ J,
              if b u then -cubeLeftEndpoint G u / cubeSideLength G u
              else cubeRightEndpoint G u / cubeSideLength G u) *
          ∏ j ∈ J, cubeCornerPoint G b₀ j) =
      ∑ b : Fin m → Bool, if b = b₀ then p (cubeCornerPoint G b₀) else 0 :=
    Finset.sum_congr rfl fun b _ ↦ hbasis b
  rw [hsum]; simp

/-- Existence of a multilinear polynomial matching arbitrary corner values on `cubeCorners G`. -/
theorem exists_multilinearFun_eqOn_cubeCorners {m : ℕ} (G : CubeGrid m)
    (p : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∃ e : Finset (Fin m) → ℝ, Set.EqOn (multilinearFun e) p (cubeCorners G) :=
  ⟨multilinearInterpCoeffs G p, fun _ hx ↦ multilinearFun_multilinearInterpCoeffs_eq G p hx⟩

end AlternatingSignaturesAndMultilinear

end Papers.arxiv_2410_03144
