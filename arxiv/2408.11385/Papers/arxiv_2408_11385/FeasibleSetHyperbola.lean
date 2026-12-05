module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2408_11385.FeasibleSetExamples

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Disconnected Two-Component Hyperbola Feasible Set

Section 6 (`secTheFeasibleSet`, equations `eqDisconnectedness0`–`eqDisconnectedness2`) of the paper:
the 4-leaf example `A = (-a, 0)`, `B = (a, 0)`, `C = (-c, 0)`, `D = (c, 0)` with `0 < c < a`,
whose admissible `(s, t)`-region and feasible set split into two path-connected branches
separated by `s = t`, together with a counterexample to the parameter sign typo (`a < 0`) in
Section 6.

## Main declarations

- `Papers.«arxiv-2408.11385».hyperbolaLeaves`,
  `Papers.«arxiv-2408.11385».hyperbolaAdmissible`: leaf placement and `(s, t)`-parameter region.
- `Papers.«arxiv-2408.11385».exists_root_hyperbolaLeaves_iff`,
  `Papers.«arxiv-2408.11385».mem_hyperbolaAdmissible_iff`,
  `Papers.«arxiv-2408.11385».hyperbolaAdmissible_clopen_split`,
  `Papers.«arxiv-2408.11385».not_isConnected_hyperbolaAdmissible`,
  `Papers.«arxiv-2408.11385».isPathConnected_hyperbolaAdmissible_gt`,
  `Papers.«arxiv-2408.11385».isPathConnected_hyperbolaAdmissible_lt`: characterization,
  disconnectedness, and branch path-connectedness of `hyperbolaAdmissible`.
- `Papers.«arxiv-2408.11385».feasibleSet_hyperbolaLeaves_clopen_split`,
  `Papers.«arxiv-2408.11385».not_isConnected_feasibleSet_hyperbolaLeaves`,
  `Papers.«arxiv-2408.11385».isPathConnected_feasibleSet_hyperbolaLeaves_gt`,
  `Papers.«arxiv-2408.11385».isPathConnected_feasibleSet_hyperbolaLeaves_lt`: disconnectedness and
  path-connectedness of both branches in `feasibleSet (hyperbolaLeaves a c)`.
- `Papers.«arxiv-2408.11385».section6_hyperbola_param_unsatisfiable`: unsatisfiability of the
  Section 6 parameter typo `a < 0`, `0 < c`, `c < a`.

## Source correspondence

- `secTheFeasibleSet`, `eqDisconnectedness0`–`eqDisconnectedness2`, `FigConnectedness`
  (`arXiv:2408.11385v1`, `Length-minimizing_LED_Trees_0824.tex`):
  `exists_root_hyperbolaLeaves_iff`, `hyperbolaAdmissible_clopen_split`,
  `not_isConnected_hyperbolaAdmissible`, `isPathConnected_hyperbolaAdmissible_gt`,
  `isPathConnected_hyperbolaAdmissible_lt`, `feasibleSet_hyperbolaLeaves_clopen_split`,
  `not_isConnected_feasibleSet_hyperbolaLeaves`, `isPathConnected_feasibleSet_hyperbolaLeaves_gt`,
  `isPathConnected_feasibleSet_hyperbolaLeaves_lt`.

## Formalization notes

- Section 6, line 394 (`arXiv:2408.11385v1`, `Length-minimizing_LED_Trees_0824.tex`): the parameter
  hypothesis `a < 0, c > 0, c < a` is unsatisfiable (`section6_hyperbola_param_unsatisfiable`); the
  intended hypothesis is `a > 0, c > 0, c < a`.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

/-! ### Disconnected 2-Component Hyperbola Region (`eqDisconnectedness0`–`eqDisconnectedness2`) -/

section DisconnectedHyperbola

private lemma dist_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_fin2_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma fin2_eq_vec {x : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (h0 : x 0 = u) (h1 : x 1 = v) : x = !₂[u, v] := by
  ext i; fin_cases i <;> assumption

private lemma dist_vec_sq_eq (u v x y z : ℝ) (h : (u - x) ^ 2 + (v - y) ^ 2 = z) :
    dist (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) !₂[x, y] = √z := by
  rw [dist_fin2_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h]

private lemma sq_sub_sqrt_le_iff {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |√u - √v| ≤ √w ↔ u + v - w ≤ 2 * √(u * v) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg w), sq_abs, Real.sq_sqrt hw]
  rw [show (√u - √v) ^ 2 = u + v - 2 * √(u * v) by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_mul hu]; ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Leaf placement `A = (-a, 0)`, `B = (a, 0)`, `C = (-c, 0)`, `D = (c, 0)` on `treeFour`. -/
def hyperbolaLeaves (a c : ℝ) : LeafVertex treeFour → EuclideanSpace ℝ (Fin 2) :=
  leaves4 !₂[-a, 0] !₂[a, 0] !₂[-c, 0] !₂[c, 0]

/-- Admissible `(s, t)`-parameter set for `hyperbolaLeaves a c`. -/
def hyperbolaAdmissible (a c : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r : EuclideanSpace ℝ (Fin 2),
    beta4 r !₂[0, p.1] !₂[0, p.2] ∈ feasibleSet (hyperbolaLeaves a c)}

private lemma hyperbola_ineq_equiv (a c s t : ℝ) :
    a ^ 2 + c ^ 2 + 2 * s * t ≤ 2 * √((a ^ 2 + s ^ 2) * (c ^ 2 + t ^ 2)) ↔
      4 * c ^ 2 * s ^ 2 - 4 * (a ^ 2 + c ^ 2) * s * t + 4 * a ^ 2 * t ^ 2 ≥
        (a ^ 2 - c ^ 2) ^ 2 := by
  have hnonneg : 0 ≤ (a ^ 2 + s ^ 2) * (c ^ 2 + t ^ 2) := by positivity
  by_cases hsign : 0 ≤ a ^ 2 + c ^ 2 + 2 * s * t
  · rw [← sq_le_sq₀ hsign (by positivity), mul_pow, Real.sq_sqrt hnonneg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have hneg : a ^ 2 + c ^ 2 + 2 * s * t < 0 := lt_of_not_ge hsign
    exact ⟨fun _ ↦ by
      nlinarith [sq_nonneg s, sq_nonneg t, sq_nonneg (a ^ 2 + c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)],
      fun _ ↦ le_trans hneg.le (by positivity)⟩

/-- Admissibility equivalence for the hyperbola region `hyperbolaLeaves a c`. -/
theorem exists_root_hyperbolaLeaves_iff (a c s t : ℝ) :
    (∃ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, s] | .right .root => !₂[0, t]) ∈
        feasibleSet (hyperbolaLeaves a c)) ↔
      4 * c ^ 2 * s ^ 2 - 4 * (a ^ 2 + c ^ 2) * s * t + 4 * a ^ 2 * t ^ 2 ≥
        (a ^ 2 - c ^ 2) ^ 2 := by
  simp_rw [show ∀ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, s] | .right .root => !₂[0, t]) =
        beta4 r !₂[0, s] !₂[0, t] from fun r ↦ funext (treeFour_elim rfl rfl rfl)]
  rw [hyperbolaLeaves, exists_root_treeFour_iff,
    dist_vec_sq_eq 0 s (-a) 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq 0 s a 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq 0 t (-c) 0 (c ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq 0 t c 0 (c ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq 0 s 0 t ((t - s) ^ 2) (by ring)]
  simp only [true_and]
  rw [abs_sub_comm, sq_sub_sqrt_le_iff (by positivity) (by positivity) (by positivity),
    show a ^ 2 + s ^ 2 + (c ^ 2 + t ^ 2) - (t - s) ^ 2 = a ^ 2 + c ^ 2 + 2 * s * t by ring]
  exact hyperbola_ineq_equiv a c s t

/-- Membership characterization of `hyperbolaAdmissible a c`. -/
theorem mem_hyperbolaAdmissible_iff (a c s t : ℝ) :
    (s, t) ∈ hyperbolaAdmissible a c ↔
      4 * c ^ 2 * s ^ 2 - 4 * (a ^ 2 + c ^ 2) * s * t + 4 * a ^ 2 * t ^ 2 ≥
        (a ^ 2 - c ^ 2) ^ 2 := by
  have h := exists_root_hyperbolaLeaves_iff a c s t
  simp_rw [show ∀ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, s] | .right .root => !₂[0, t]) =
        beta4 r !₂[0, s] !₂[0, t] from fun r ↦ funext (treeFour_elim rfl rfl rfl)] at h
  simpa only [hyperbolaAdmissible, Set.mem_ofPred_eq] using h

/-- The origin `(0, 0)` is not admissible when `0 < c < a`. -/
theorem hyperbola_origin_not_admissible {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    ¬ ∃ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, 0] | .right .root => !₂[0, 0]) ∈
        feasibleSet (hyperbolaLeaves a c) := by
  rw [exists_root_hyperbolaLeaves_iff]
  have hpos : 0 < (a ^ 2 - c ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith); linarith

/-- Explicit admissible witness `(0, -a)` in the upper-half component `{s > t}`. -/
theorem hyperbola_witness_gt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    0 > -a ∧ ∃ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, 0] | .right .root => !₂[0, -a]) ∈
        feasibleSet (hyperbolaLeaves a c) := by
  refine ⟨by linarith, (exists_root_hyperbolaLeaves_iff a c 0 (-a)).2 ?_⟩
  have hpos : 0 < (a ^ 2 + c ^ 2) * (3 * a ^ 2 - c ^ 2) := mul_pos (by positivity) (by nlinarith)
  nlinarith

/-- Explicit admissible witness `(0, a)` in the lower-half component `{s < t}`. -/
theorem hyperbola_witness_lt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    (0 : ℝ) < a ∧ ∃ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, 0] | .right .root => !₂[0, a]) ∈
        feasibleSet (hyperbolaLeaves a c) := by
  refine ⟨by linarith, (exists_root_hyperbolaLeaves_iff a c 0 a).2 ?_⟩
  have hpos : 0 < (a ^ 2 + c ^ 2) * (3 * a ^ 2 - c ^ 2) := mul_pos (by positivity) (by nlinarith)
  nlinarith

/-- No admissible pair `(s, t)` lies on the diagonal `s = t` when `0 < c < a`. -/
theorem hyperbolaAdmissible_fst_ne_snd {a c : ℝ} (hc : 0 < c) (hca : c < a)
    {p : ℝ × ℝ} (hp : p ∈ hyperbolaAdmissible a c) : p.1 ≠ p.2 := by
  intro heq
  rw [mem_hyperbolaAdmissible_iff] at hp
  have hzero : 4 * c ^ 2 * p.1 ^ 2 - 4 * (a ^ 2 + c ^ 2) * p.1 * p.2 + 4 * a ^ 2 * p.2 ^ 2 = 0 :=
    by rw [heq]; ring
  have hpos : 0 < (a ^ 2 - c ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith); linarith

private lemma clopen_split_of_ne {X : Type*} [TopologicalSpace X] {S : Set X}
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hne : ∀ x ∈ S, f x ≠ g x)
    (xgt : X) (hxgt : xgt ∈ S) (hgt : f xgt > g xgt)
    (xlt : X) (hxlt : xlt ∈ S) (hlt : f xlt < g xlt) :
    let U : Set S := {x | f x.1 > g x.1}
    let V : Set S := {x | f x.1 < g x.1}
    IsOpen U ∧ IsClosed U ∧ U.Nonempty ∧ IsOpen V ∧ IsClosed V ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = Set.univ := by
  intro U V
  have hU_open : IsOpen U := isOpen_lt (hg.comp continuous_subtype_val)
    (hf.comp continuous_subtype_val)
  have hV_open : IsOpen V := isOpen_lt (hf.comp continuous_subtype_val)
    (hg.comp continuous_subtype_val)
  have hcompl : Uᶜ = V := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, U, V]
    exact ⟨fun h ↦ lt_of_le_of_ne h (hne x.1 x.2), le_of_lt⟩
  have hV_compl : Vᶜ = U := by rw [← hcompl, compl_compl]
  refine ⟨hU_open, isOpen_compl_iff.1 (hcompl ▸ hV_open), ⟨⟨xgt, hxgt⟩, hgt⟩,
    hV_open, isOpen_compl_iff.1 (hV_compl ▸ hU_open), ⟨⟨xlt, hxlt⟩, hlt⟩, ?_, ?_⟩
  · rw [Set.disjoint_iff]; rintro x ⟨h1, h2⟩; dsimp [U, V] at h1 h2; exact lt_asymm h1 h2
  · ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, U, V]
    exact lt_or_gt_of_ne (Ne.symm (hne x.1 x.2))

private lemma not_isConnected_of_ne_split {X : Type*} [TopologicalSpace X] {S : Set X}
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hne : ∀ x ∈ S, f x ≠ g x)
    (xgt : X) (hxgt : xgt ∈ S) (hgt : f xgt > g xgt)
    (xlt : X) (hxlt : xlt ∈ S) (hlt : f xlt < g xlt) : ¬ IsConnected S := by
  intro ⟨_, hpre⟩
  obtain ⟨x, _, hxu, hxv⟩ := hpre {x | f x > g x} {x | f x < g x} (isOpen_lt hg hf)
    (isOpen_lt hf hg) (fun x hx ↦ lt_or_gt_of_ne (Ne.symm (hne x hx)))
    ⟨xgt, hxgt, hgt⟩ ⟨xlt, hxlt, hlt⟩
  exact lt_asymm (Set.mem_ofPred_eq.mp hxu) (Set.mem_ofPred_eq.mp hxv)

/-- Clopen separation of `hyperbolaAdmissible a c` by the line `s = t`. -/
theorem hyperbolaAdmissible_clopen_split {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    let U : Set (hyperbolaAdmissible a c) := {p | p.1.1 > p.1.2}
    let V : Set (hyperbolaAdmissible a c) := {p | p.1.1 < p.1.2}
    IsOpen U ∧ IsClosed U ∧ U.Nonempty ∧ IsOpen V ∧ IsClosed V ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = Set.univ := by
  obtain ⟨hgt, r1, hr1⟩ := hyperbola_witness_gt hc hca
  obtain ⟨hlt, r2, hr2⟩ := hyperbola_witness_lt hc hca
  exact clopen_split_of_ne continuous_fst continuous_snd
    (fun _ hp ↦ hyperbolaAdmissible_fst_ne_snd hc hca hp) (0, -a) ⟨r1, hr1⟩ hgt (0, a) ⟨r2, hr2⟩ hlt

/-- The admissible `(s, t)`-region for `hyperbolaLeaves a c` is disconnected. -/
theorem not_isConnected_hyperbolaAdmissible {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    ¬ IsConnected (hyperbolaAdmissible a c) := by
  obtain ⟨hgt, r1, hr1⟩ := hyperbola_witness_gt hc hca
  obtain ⟨hlt, r2, hr2⟩ := hyperbola_witness_lt hc hca
  exact not_isConnected_of_ne_split continuous_fst continuous_snd
    (fun _ hp ↦ hyperbolaAdmissible_fst_ne_snd hc hca hp) (0, -a) ⟨r1, hr1⟩ hgt (0, a) ⟨r2, hr2⟩ hlt

private lemma hyperbola_quad_diff_id (a c t u : ℝ) :
    4 * c ^ 2 * (t + u) ^ 2 - 4 * (a ^ 2 + c ^ 2) * (t + u) * t + 4 * a ^ 2 * t ^ 2 =
      4 * c ^ 2 * u ^ 2 - 4 * (a ^ 2 - c ^ 2) * u * t := by
  ring

private lemma joinedIn_seg_prod {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2) ∈ S) :
    JoinedIn S p q := by
  refine JoinedIn.ofLine (f := fun θ : ℝ ↦ ((1 - θ) * p.1 + θ * q.1, (1 - θ) * p.2 + θ * q.2))
    (by fun_prop) (by ext <;> simp) (by ext <;> simp) ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact h θ hθ

/-- The upper-half component `{(s, t) ∈ hyperbolaAdmissible a c | s > t}` is path-connected when
`0 < c < a`. -/
theorem isPathConnected_hyperbolaAdmissible_gt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    IsPathConnected (hyperbolaAdmissible a c ∩ {p | p.1 > p.2}) := by
  have ha : 0 < a := lt_trans hc hca
  obtain ⟨hgt0, r0, hr0⟩ := hyperbola_witness_gt hc hca
  refine ⟨(0, -a), ⟨⟨r0, hr0⟩, hgt0⟩, ?_⟩
  rintro ⟨s, t⟩ ⟨hp, hst⟩
  have hst' : t < s := hst
  set u : ℝ := s - t; have hu : 0 < u := sub_pos.2 hst'
  have hp_ineq : (a ^ 2 - c ^ 2) ^ 2 ≤ 4 * c ^ 2 * u ^ 2 - 4 * (a ^ 2 - c ^ 2) * u * t := by
    have hmem := (mem_hyperbolaAdmissible_iff a c s t).1 hp
    rwa [show s = t + u by dsimp [u]; ring, hyperbola_quad_diff_id] at hmem
  set m : ℝ := min u a; have hm_pos : 0 < m := lt_min hu ha
  have hac_pos : 0 < a ^ 2 - c ^ 2 := by nlinarith
  set M : ℝ := max a (-t) + (a ^ 2 - c ^ 2) / (4 * m)
  have hMa : a ≤ M := le_trans (le_max_left a (-t)) (le_add_of_nonneg_right (by positivity))
  have hM_bound : (a ^ 2 - c ^ 2) ^ 2 ≤ 4 * (a ^ 2 - c ^ 2) * m * M := by
    have hfrac : (a ^ 2 - c ^ 2) / (4 * m) ≤ M :=
      le_add_of_nonneg_left (le_trans ha.le (le_max_left a (-t)))
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 4 * m)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul; nlinarith
  let S : Set (ℝ × ℝ) := hyperbolaAdmissible a c ∩ {p | p.1 > p.2}
  have hseg_t : ∀ u' t1 t2 : ℝ, 0 < u' → t1 ≤ t2 →
      (a ^ 2 - c ^ 2) ^ 2 ≤ 4 * c ^ 2 * u' ^ 2 - 4 * (a ^ 2 - c ^ 2) * u' * t2 →
      JoinedIn S (t1 + u', t1) (t2 + u', t2) := fun u' t1 t2 hu' ht12 hbd ↦ by
    refine joinedIn_seg_prod fun θ hθ ↦ ?_
    set tθ := (1 - θ) * t1 + θ * t2
    have htθ : tθ ≤ t2 := by nlinarith [hθ.1, hθ.2]
    rw [show (1 - θ) * (t1 + u') + θ * (t2 + u') = tθ + u' by dsimp [tθ]; ring]
    refine ⟨(mem_hyperbolaAdmissible_iff a c (tθ + u') tθ).2 ?_,
      Set.mem_ofPred_eq.mpr (by dsimp; linarith)⟩
    rw [hyperbola_quad_diff_id]
    have hle := mul_le_mul_of_nonneg_left htθ (by positivity : 0 ≤ 4 * (a ^ 2 - c ^ 2) * u')
    linarith only [hbd, hle]
  have hj1 : JoinedIn S (0, -a) (-M + a, -M) := by
    have hbase : (a ^ 2 - c ^ 2) ^ 2 ≤ 4 * c ^ 2 * a ^ 2 - 4 * (a ^ 2 - c ^ 2) * a * (-a) := by
      have := (mem_hyperbolaAdmissible_iff a c 0 (-a)).1 ⟨r0, hr0⟩
      simpa only [show (0 : ℝ) = -a + a by ring, hyperbola_quad_diff_id] using this
    simpa [neg_add_cancel] using (hseg_t a (-M) (-a) ha (by linarith) hbase).symm
  have hj2 : JoinedIn S (-M + a, -M) (-M + u, -M) := by
    refine joinedIn_seg_prod fun θ hθ ↦ ?_
    set uθ := (1 - θ) * a + θ * u
    have huθ_ge : m ≤ uθ := by
      have := add_le_add
        (mul_le_mul_of_nonneg_left (min_le_right u a) (by linarith [hθ.2] : 0 ≤ 1 - θ))
        (mul_le_mul_of_nonneg_left (min_le_left u a) hθ.1)
      linarith
    rw [show (1 - θ) * (-M + a) + θ * (-M + u) = -M + uθ by dsimp [uθ]; ring,
      show (1 - θ) * (-M) + θ * (-M) = -M by ring]
    refine ⟨(mem_hyperbolaAdmissible_iff a c (-M + uθ) (-M)).2 ?_,
      Set.mem_ofPred_eq.mpr (by dsimp; linarith [lt_of_lt_of_le hm_pos huθ_ge])⟩
    rw [hyperbola_quad_diff_id, show 4 * c ^ 2 * uθ ^ 2 - 4 * (a ^ 2 - c ^ 2) * uθ * (-M) =
      4 * c ^ 2 * uθ ^ 2 + 4 * (a ^ 2 - c ^ 2) * uθ * M by ring]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left huθ_ge (by positivity : 0 ≤ 4 * (a ^ 2 - c ^ 2)))
      (le_trans ha.le hMa)
    have h2 : 0 ≤ 4 * c ^ 2 * uθ ^ 2 := by positivity
    linarith only [hM_bound, h1, h2]
  have hj3 : JoinedIn S (-M + u, -M) (s, t) := by
    have hMt : -t ≤ M := le_trans (le_max_right a (-t)) (le_add_of_nonneg_right (by positivity))
    simpa [show t + u = s by dsimp [u]; ring] using hseg_t u (-M) t hu (by linarith) hp_ineq
  exact (hj1.trans hj2).trans hj3

/-- The lower-half component `{(s, t) ∈ hyperbolaAdmissible a c | s < t}` is path-connected when
`0 < c < a`. -/
theorem isPathConnected_hyperbolaAdmissible_lt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    IsPathConnected (hyperbolaAdmissible a c ∩ {p | p.1 < p.2}) := by
  have him : (fun p : ℝ × ℝ ↦ (-p.1, -p.2)) '' (hyperbolaAdmissible a c ∩ {p | p.1 > p.2}) =
      hyperbolaAdmissible a c ∩ {p | p.1 < p.2} := by
    ext ⟨s, t⟩; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨s', t'⟩, ⟨hmem, hgt⟩, hEq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [mem_hyperbolaAdmissible_iff] at hmem ⊢
      exact ⟨by simpa only [neg_sq, mul_neg, neg_mul, neg_neg] using hmem, by linarith⟩
    · rintro ⟨hmem, hlt⟩; refine ⟨(-s, -t), ⟨?_, by linarith⟩, by simp⟩
      rw [mem_hyperbolaAdmissible_iff] at hmem ⊢
      simpa only [neg_sq, mul_neg, neg_mul, neg_neg] using hmem
  rw [← him]
  exact (isPathConnected_hyperbolaAdmissible_gt hc hca).image
    (continuous_fst.neg.prodMk continuous_snd.neg)

private lemma feasibleSet_hyperbolaLeaves_param {a c : ℝ} (hc : 0 < c) (hca : c < a)
    {β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)}
    (hβ : β ∈ feasibleSet (hyperbolaLeaves a c)) :
    (β (.left .root) 1, β (.right .root) 1) ∈ hyperbolaAdmissible a c := by
  have hmem := (mem_feasibleSet_treeFour_iff _ _ _ _ β).1 hβ
  have hX : β (.left .root) = !₂[0, β (.left .root) 1] :=
    fin2_eq_vec (bisector_vertical_eq_zero (lt_trans hc hca).ne' hmem.1) rfl
  have hY : β (.right .root) = !₂[0, β (.right .root) 1] :=
    fin2_eq_vec (bisector_vertical_eq_zero hc.ne' hmem.2.1) rfl
  refine ⟨β .root, ?_⟩
  rwa [show beta4 (β .root) !₂[0, β (.left .root) 1] !₂[0, β (.right .root) 1] = β from
    funext (treeFour_elim rfl hX.symm hY.symm)]

/-- Every feasible configuration for `hyperbolaLeaves a c` satisfies `s ≠ t`. -/
theorem feasibleSet_hyperbolaLeaves_y_ne {a c : ℝ} (hc : 0 < c) (hca : c < a)
    {β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)}
    (hβ : β ∈ feasibleSet (hyperbolaLeaves a c)) :
    β (.left .root) 1 ≠ β (.right .root) 1 :=
  hyperbolaAdmissible_fst_ne_snd hc hca (feasibleSet_hyperbolaLeaves_param hc hca hβ)

private lemma cont_coord1_treeFour (v : InnerVertex treeFour) :
    Continuous (fun β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) ↦ β v 1) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (continuous_apply v)

/-- Clopen separation of `feasibleSet (hyperbolaLeaves a c)` by
`β (.left .root) 1 - β (.right .root) 1`. -/
theorem feasibleSet_hyperbolaLeaves_clopen_split {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    let U : Set (feasibleSet (hyperbolaLeaves a c)) :=
      {β | β.1 (.left .root) 1 > β.1 (.right .root) 1}
    let V : Set (feasibleSet (hyperbolaLeaves a c)) :=
      {β | β.1 (.left .root) 1 < β.1 (.right .root) 1}
    IsOpen U ∧ IsClosed U ∧ U.Nonempty ∧ IsOpen V ∧ IsClosed V ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = Set.univ := by
  obtain ⟨hgt, r1, hr1⟩ := hyperbola_witness_gt hc hca
  obtain ⟨hlt, r2, hr2⟩ := hyperbola_witness_lt hc hca
  exact clopen_split_of_ne (cont_coord1_treeFour (.left .root))
    (cont_coord1_treeFour (.right .root))
    (fun _ hβ ↦ feasibleSet_hyperbolaLeaves_y_ne hc hca hβ) _ hr1 hgt _ hr2 hlt

/-- Disconnectedness of `feasibleSet (hyperbolaLeaves a c)` when `0 < c < a`. -/
theorem not_isConnected_feasibleSet_hyperbolaLeaves {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    ¬ IsConnected (feasibleSet (hyperbolaLeaves a c)) := by
  obtain ⟨hgt, r1, hr1⟩ := hyperbola_witness_gt hc hca
  obtain ⟨hlt, r2, hr2⟩ := hyperbola_witness_lt hc hca
  exact not_isConnected_of_ne_split (cont_coord1_treeFour (.left .root))
    (cont_coord1_treeFour (.right .root))
    (fun _ hβ ↦ feasibleSet_hyperbolaLeaves_y_ne hc hca hβ) _ hr1 hgt _ hr2 hlt

private lemma fin2_eq_smul_add (u v : ℝ) :
    (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) =
      u • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        v • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext i; fin_cases i <;> simp

private lemma mem_feasibleSet_hyperbolaLeaves_pts {a c s t : ℝ} (r : EuclideanSpace ℝ (Fin 2)) :
    beta4 r !₂[0, s] !₂[0, t] ∈ feasibleSet (hyperbolaLeaves a c) ↔
      dist r !₂[0, s] - dist r !₂[0, t] = √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2) := by
  rw [hyperbolaLeaves, mem_feasibleSet_treeFour_iff]
  simp only [beta4_root, beta4_left, beta4_right,
    dist_vec_sq_eq 0 s (-a) 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq 0 s a 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq 0 t (-c) 0 (c ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq 0 t c 0 (c ^ 2 + t ^ 2) (by ring), true_and]
  exact ⟨fun h ↦ by linarith only [h], fun h ↦ by linarith only [h]⟩

private noncomputable def hyperbolaAxisRoot (a c s t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, (s + t + √(a ^ 2 + s ^ 2) - √(c ^ 2 + t ^ 2)) / 2]

private noncomputable def hyperbolaLift (a c : ℝ) (p : ℝ × ℝ) :
    InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) :=
  beta4 (hyperbolaAxisRoot a c p.1 p.2) !₂[0, p.1] !₂[0, p.2]

private lemma continuous_hyperbolaLift (a c : ℝ) : Continuous (hyperbolaLift a c) := by
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hy : ∀ y : ℝ, (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) = y • e2 := fun y ↦ by
    ext i; fin_cases i <;> simp [e2]
  have hfn : hyperbolaLift a c = fun p : ℝ × ℝ ↦ beta4
      (((p.1 + p.2 + √(a ^ 2 + p.1 ^ 2) - √(c ^ 2 + p.2 ^ 2)) / 2) • e2)
      (p.1 • e2) (p.2 • e2) := by
    funext p; refine funext (treeFour_elim ?_ ?_ ?_) <;>
      simp [hyperbolaLift, hyperbolaAxisRoot, hy]
  rw [hfn]
  exact continuous_pi (treeFour_elim
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      (p.1 + p.2 + √(a ^ 2 + p.1 ^ 2) - √(c ^ 2 + p.2 ^ 2)) / 2).smul continuous_const)
    (continuous_fst.smul continuous_const) (continuous_snd.smul continuous_const))

private lemma hyperbolaLift_mem {a c : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ hyperbolaAdmissible a c) (hst : p.1 > p.2) :
    hyperbolaLift a c p ∈
      feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 > β (.right .root) 1} := by
  rcases p with ⟨s, t⟩; dsimp only at hst
  have htri : |√(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2)| ≤ s - t := by
    obtain ⟨r, hr⟩ := hp
    have h1 := (exists_root_hyperbola_iff !₂[0, s] !₂[0, t]
      (√(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2))).1 ⟨r, (mem_feasibleSet_hyperbolaLeaves_pts r).1 hr⟩
    rwa [dist_vec_sq_eq 0 s 0 t ((s - t) ^ 2) (by ring), Real.sqrt_sq (by linarith)] at h1
  obtain ⟨ht1, ht2⟩ := abs_le.1 htri
  set y0 : ℝ := (s + t + √(a ^ 2 + s ^ 2) - √(c ^ 2 + t ^ 2)) / 2
  refine ⟨?_, by simpa [hyperbolaLift] using hst⟩
  rw [hyperbolaLift, mem_feasibleSet_hyperbolaLeaves_pts, hyperbolaAxisRoot,
    dist_vec_sq_eq 0 y0 0 s ((s - y0) ^ 2) (by ring),
    Real.sqrt_sq (by dsimp [y0]; linarith only [ht1]),
    dist_vec_sq_eq 0 y0 0 t ((y0 - t) ^ 2) (by ring),
    Real.sqrt_sq (by dsimp [y0]; linarith only [ht2])]
  dsimp [y0]; ring

private lemma hyperbola_branch_nondeg_diff {ε h m u : ℝ} (hlt : |h| < ε) :
    let b := √(ε ^ 2 - h ^ 2)
    dist (!₂[u, m - (h / b) * √(u ^ 2 + b ^ 2)] : EuclideanSpace ℝ (Fin 2)) !₂[0, m + ε] -
      dist (!₂[u, m - (h / b) * √(u ^ 2 + b ^ 2)] : EuclideanSpace ℝ (Fin 2)) !₂[0, m - ε] =
      2 * h := by
  intro b
  have hb2 : 0 < ε ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hlt]
  have hb_pos : 0 < b := Real.sqrt_pos.2 hb2
  have hb_sq : b ^ 2 = ε ^ 2 - h ^ 2 := Real.sq_sqrt hb2.le
  set R := √(u ^ 2 + b ^ 2)
  have hR_sq : R ^ 2 = u ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hR_ge : b ≤ R := by
    conv_lhs => rw [← Real.sqrt_sq hb_pos.le]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg u))
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg h) hlt
  have hεR : ε ≤ (ε / b) * R := by
    calc ε = (ε / b) * b := by field_simp [hb_pos.ne']
      _ ≤ (ε / b) * R := mul_le_mul_of_nonneg_left hR_ge (by positivity)
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hlt
  have hd_id : ∀ k : ℝ, k ^ 2 = 1 →
      u ^ 2 + (m - (h / b) * R - (m + k * ε)) ^ 2 = ((ε / b) * R + k * h) ^ 2 := fun k hk ↦ by
    rw [show u ^ 2 = R ^ 2 - b ^ 2 by linarith only [hR_sq]]
    have hq : ((ε / b) * R + k * h) ^ 2 -
        (R ^ 2 - b ^ 2 + (m - (h / b) * R - (m + k * ε)) ^ 2) =
        (R ^ 2 / b ^ 2 - 1) * (ε ^ 2 - h ^ 2 - b ^ 2) + (k ^ 2 - 1) * (h ^ 2 - ε ^ 2) := by
      field_simp [hb_pos.ne']; ring
    have h0 : (R ^ 2 / b ^ 2 - 1) * (ε ^ 2 - h ^ 2 - b ^ 2) +
        (k ^ 2 - 1) * (h ^ 2 - ε ^ 2) = 0 := by rw [← hb_sq, hk]; ring
    linarith only [hq, h0]
  rw [dist_vec_sq_eq u (m - (h / b) * R) 0 (m + ε) (((ε / b) * R + h) ^ 2)
      (by rw [sub_zero]; simpa using hd_id 1 (one_pow 2)),
    Real.sqrt_sq (by linarith only [hεR, hlo]),
    dist_vec_sq_eq u (m - (h / b) * R) 0 (m - ε) (((ε / b) * R - h) ^ 2)
      (by rw [sub_zero]; simpa [sub_eq_add_neg] using hd_id (-1) (by norm_num)),
    Real.sqrt_sq (by linarith only [hεR, hhi])]
  ring

private lemma hyperbola_branch_dichotomy {ε h m rx ry : ℝ} (hε : 0 < ε) (hle : |h| ≤ ε)
    (hd : dist (!₂[rx, ry] : EuclideanSpace ℝ (Fin 2)) !₂[0, m + ε] -
      dist (!₂[rx, ry] : EuclideanSpace ℝ (Fin 2)) !₂[0, m - ε] = 2 * h) :
    (|h| < ε → ry = m - (h / √(ε ^ 2 - h ^ 2)) * √(rx ^ 2 + √(ε ^ 2 - h ^ 2) ^ 2)) ∧
      (¬ |h| < ε → rx = 0 ∧ ((h = ε ∧ ry ≤ m - ε) ∨ (h = -ε ∧ m + ε ≤ ry))) := by
  set dx := dist (!₂[rx, ry] : EuclideanSpace ℝ (Fin 2)) !₂[0, m + ε]
  set dy := dist (!₂[rx, ry] : EuclideanSpace ℝ (Fin 2)) !₂[0, m - ε]
  set Sxy := dx + dy
  have htri : dist (!₂[0, m + ε] : EuclideanSpace ℝ (Fin 2)) !₂[0, m - ε] = 2 * ε := by
    rw [dist_vec_sq_eq 0 (m + ε) 0 (m - ε) ((2 * ε) ^ 2) (by ring),
      Real.sqrt_sq (by linarith only [hε])]
  have hsum : 2 * ε ≤ Sxy := by
    linarith only [htri,
      dist_triangle_left (!₂[0, m + ε] : EuclideanSpace ℝ (Fin 2)) !₂[0, m - ε] !₂[rx, ry]]
  have hdx : dx ^ 2 = rx ^ 2 + (ry - m - ε) ^ 2 := by
    dsimp [dx]; rw [dist_fin2_sq]
    simp only [Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one]; ring
  have hdy : dy ^ 2 = rx ^ 2 + (ry - m + ε) ^ 2 := by
    dsimp [dy]; rw [dist_fin2_sq]
    simp only [Matrix.cons_val_zero, sub_zero, Matrix.cons_val_one]; ring
  have hlin : h * Sxy = -2 * ε * (ry - m) := by
    have h1 : (dx + dy) * (dx - dy) = dx ^ 2 - dy ^ 2 := by ring
    rw [hd, hdx, hdy] at h1; linarith only [h1]
  have hsq : Sxy ^ 2 = 4 * (rx ^ 2 + (ry - m) ^ 2 + ε ^ 2 - h ^ 2) := by
    have h1 : (dx + dy) ^ 2 + (dx - dy) ^ 2 = 2 * (dx ^ 2 + dy ^ 2) := by ring
    rw [hd, hdx, hdy] at h1; linarith only [h1]
  set y' := ry - m
  have h4 : 4 * ε ^ 2 * y' ^ 2 = h ^ 2 * (4 * (rx ^ 2 + y' ^ 2 + ε ^ 2 - h ^ 2)) := by
    have h1 := congrArg (fun z : ℝ ↦ z ^ 2) hlin; rw [mul_pow, hsq] at h1; linarith only [h1]
  constructor
  · intro hlt
    have hb2 : 0 < ε ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hlt]
    set b := √(ε ^ 2 - h ^ 2); have hb_pos : 0 < b := Real.sqrt_pos.2 hb2
    have hb_sq : b ^ 2 = ε ^ 2 - h ^ 2 := Real.sq_sqrt hb2.le
    set R0 := √(rx ^ 2 + b ^ 2); have hR0_pos : 0 < R0 := Real.sqrt_pos.2 (by positivity)
    have hR0_sq : R0 ^ 2 = rx ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hby_sq : (b * y') ^ 2 = (-h * R0) ^ 2 := by
      have h5 : b ^ 2 * y' ^ 2 = h ^ 2 * (rx ^ 2 + b ^ 2) := by
        have := show (ε ^ 2 - h ^ 2) * y' ^ 2 = h ^ 2 * (rx ^ 2 + (ε ^ 2 - h ^ 2)) by
          linarith only [h4]
        rwa [← hb_sq] at this
      calc (b * y') ^ 2 = b ^ 2 * y' ^ 2 := by ring
        _ = h ^ 2 * (rx ^ 2 + b ^ 2) := h5
        _ = (-h * R0) ^ 2 := by rw [← hR0_sq]; ring
    have hby_eq : b * y' = -h * R0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hby_sq with hp | hn
      · exact hp
      · by_cases hh0 : h = 0
        · simpa [hh0] using hn
        · exfalso
          have h1 := mul_nonneg (sq_nonneg h) (le_trans (by linarith only [hε]) hsum)
          have h2 : 0 ≤ -2 * ε * (h * y') := by linear_combination h1 + h * hlin
          have hy_le : h * y' ≤ 0 := by nlinarith only [hε, h2]
          have hle := mul_nonpos_of_nonneg_of_nonpos hb_pos.le hy_le
          have hpos := mul_pos (sq_pos_of_ne_zero hh0) hR0_pos
          linarith only [hpos, hle, show b * (h * y') = h ^ 2 * R0 by linear_combination h * hn]
    have hy' : y' = -(h / b) * R0 := by field_simp [hb_pos.ne']; linarith only [hby_eq]
    dsimp [y'] at hy'; linarith only [hy']
  · intro hnlt
    have hh_sq : h ^ 2 = ε ^ 2 := by rw [← sq_abs h, le_antisymm hle (le_of_not_gt hnlt)]
    have hrx0 : rx = 0 := by
      have h4' : 4 * ε ^ 2 * y' ^ 2 = 4 * ε ^ 2 * (rx ^ 2 + y' ^ 2) := by
        rw [hh_sq] at h4; linarith only [h4]
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 (by linarith only [h4'] :
        4 * ε ^ 2 * rx ^ 2 = 0)).resolve_left (by positivity))
    refine ⟨hrx0, ?_⟩
    rcases eq_or_eq_neg_of_sq_eq_sq h ε hh_sq with hh | hh
    · left; refine ⟨hh, ?_⟩
      rw [hh] at hlin
      have h2 := mul_left_cancel₀ hε.ne' (by linear_combination hlin : ε * Sxy = ε * (-2 * y'))
      dsimp [y'] at h2; linarith only [hsum, h2]
    · right; refine ⟨hh, ?_⟩
      rw [hh] at hlin
      have h2 := mul_left_cancel₀ (neg_ne_zero.2 hε.ne')
        (by linear_combination hlin : (-ε) * Sxy = (-ε) * (2 * y'))
      dsimp [y'] at h2; linarith only [hsum, h2]

private lemma joinedIn_hyperbola_vert_seg {a c s t ry w : ℝ} (hst : t < s)
    (hX : ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
      let rθ := (1 - θ) * ry + θ * w
      |rθ - s| - |rθ - t| = √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2))
    (hw : hyperbolaAxisRoot a c s t = !₂[0, w]) :
    JoinedIn
      (feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 > β (.right .root) 1})
      (beta4 !₂[0, ry] !₂[0, s] !₂[0, t]) (hyperbolaLift a c (s, t)) := by
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hy : ∀ y : ℝ, (!₂[0, y] : EuclideanSpace ℝ (Fin 2)) = y • e2 := fun y ↦ by
    ext i; fin_cases i <;> simp [e2]
  let γFun : ℝ → InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    beta4 (((1 - θ) * ry + θ * w) • e2) !₂[0, s] !₂[0, t]
  have hcont : Continuous γFun := continuous_pi (treeFour_elim
    ((by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * ry + θ * w).smul continuous_const)
    continuous_const continuous_const)
  have h0 : γFun 0 = beta4 !₂[0, ry] !₂[0, s] !₂[0, t] := by
    refine funext (treeFour_elim ?_ rfl rfl); simp [γFun, ← hy]
  have h1 : γFun 1 = hyperbolaLift a c (s, t) := by
    refine funext (treeFour_elim ?_ rfl rfl); simp [γFun, ← hy, hyperbolaLift, hw]
  refine JoinedIn.ofLine hcont.continuousOn h0 h1 ?_
  rintro _ ⟨θ, hθ, rfl⟩
  refine ⟨?_, by simp [γFun, hst]⟩
  dsimp only [γFun]
  rw [← hy, mem_feasibleSet_hyperbolaLeaves_pts,
    dist_vec_sq_eq 0 ((1 - θ) * ry + θ * w) 0 s (((1 - θ) * ry + θ * w - s) ^ 2) (by ring),
    dist_vec_sq_eq 0 ((1 - θ) * ry + θ * w) 0 t (((1 - θ) * ry + θ * w - t) ^ 2) (by ring),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  exact hX θ hθ

private lemma joinedIn_hyperbola_branch_gt {a c : ℝ} (hc : 0 < c) (hca : c < a)
    {β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)}
    (hβ : β ∈ feasibleSet (hyperbolaLeaves a c))
    (hst : β (.left .root) 1 > β (.right .root) 1) :
    JoinedIn
      (feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 > β (.right .root) 1})
      β (hyperbolaLift a c (β (.left .root) 1, β (.right .root) 1)) := by
  set s : ℝ := β (.left .root) 1; set t : ℝ := β (.right .root) 1
  have hst' : t < s := hst
  have hmem := (mem_feasibleSet_treeFour_iff _ _ _ _ β).1 hβ
  have hX : β (.left .root) = !₂[0, s] :=
    fin2_eq_vec (bisector_vertical_eq_zero (lt_trans hc hca).ne' hmem.1) rfl
  have hY : β (.right .root) = !₂[0, t] :=
    fin2_eq_vec (bisector_vertical_eq_zero hc.ne' hmem.2.1) rfl
  set rx : ℝ := β .root 0; set ry : ℝ := β .root 1
  have hR : β .root = !₂[rx, ry] := fin2_eq_vec rfl rfl
  set ε : ℝ := (s - t) / 2; have hε : 0 < ε := by dsimp [ε]; linarith only [hst']
  set m : ℝ := (s + t) / 2
  set d : ℝ := √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2); set h : ℝ := d / 2
  have hms : m + ε = s := by dsimp [m, ε]; ring
  have hmt : m - ε = t := by dsimp [m, ε]; ring
  have hd : dist (!₂[rx, ry] : EuclideanSpace ℝ (Fin 2)) !₂[0, m + ε] -
      dist (!₂[rx, ry] : EuclideanSpace ℝ (Fin 2)) !₂[0, m - ε] = 2 * h := by
    have h2 := hmem.2.2
    rw [hX, hY, hR, dist_vec_sq_eq 0 s (-a) 0 (a ^ 2 + s ^ 2) (by ring),
      dist_vec_sq_eq 0 t (-c) 0 (c ^ 2 + t ^ 2) (by ring)] at h2
    rw [hms, hmt]; dsimp [h, d]; linarith only [h2]
  have h_abs_le : |h| ≤ ε := by
    have h1 := (exists_root_hyperbola_iff !₂[0, s] !₂[0, t] d).1 ⟨!₂[rx, ry], by
      rw [← hms, ← hmt, hd]; dsimp [h]; ring⟩
    rw [dist_vec_sq_eq 0 s 0 t ((2 * ε) ^ 2) (by dsimp [ε]; ring),
      Real.sqrt_sq (by linarith only [hε])] at h1
    have h2 : |2 * h| = 2 * |h| := by rw [abs_mul, abs_of_pos two_pos]
    rw [show d = 2 * h by dsimp [h]; ring, h2] at h1; linarith only [h1]
  obtain ⟨hnondeg, hdeg⟩ := hyperbola_branch_dichotomy hε h_abs_le hd
  by_cases hlt : |h| < ε
  · have hb2 : 0 < ε ^ 2 - h ^ 2 := by nlinarith [abs_lt.1 hlt]
    set b := √(ε ^ 2 - h ^ 2); have hb_pos : 0 < b := Real.sqrt_pos.2 hb2
    have hry := hnondeg hlt
    let γFun : ℝ → InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) := fun θ ↦
      beta4 (((1 - θ) * rx) • !₂[1, 0] + (m - (h / b) * √(((1 - θ) * rx) ^ 2 + b ^ 2)) • !₂[0, 1])
        !₂[0, s] !₂[0, t]
    have hrvec : ∀ θ : ℝ, ((1 - θ) * rx) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (m - (h / b) * √(((1 - θ) * rx) ^ 2 + b ^ 2)) • !₂[0, 1] =
        !₂[(1 - θ) * rx, m - (h / b) * √(((1 - θ) * rx) ^ 2 + b ^ 2)] :=
      fun θ ↦ (fin2_eq_smul_add _ _).symm
    have hcont : Continuous γFun := continuous_pi (treeFour_elim
      (((by fun_prop : Continuous fun θ : ℝ ↦ (1 - θ) * rx).smul continuous_const).add
        ((by fun_prop : Continuous fun θ : ℝ ↦
          m - (h / b) * √(((1 - θ) * rx) ^ 2 + b ^ 2)).smul continuous_const))
      continuous_const continuous_const)
    have h0 : γFun 0 = β := by
      refine funext (treeFour_elim ?_ hX.symm hY.symm)
      dsimp only [γFun]; rw [beta4_root, hrvec, sub_zero, one_mul, ← hry, ← hR]
    have h1 : γFun 1 = hyperbolaLift a c (s, t) := by
      refine funext (treeFour_elim ?_ rfl rfl)
      dsimp only [γFun]; rw [beta4_root, hrvec, sub_self, zero_mul, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq hb_pos.le, div_mul_cancel₀ _ hb_pos.ne', hyperbolaLift, beta4_root,
        hyperbolaAxisRoot]
      congr 1; ext i; fin_cases i <;> simp; dsimp [m, h, d]; ring
    refine JoinedIn.ofLine hcont.continuousOn h0 h1 ?_
    rintro _ ⟨θ, _, rfl⟩
    refine ⟨?_, by simp [γFun, hst']⟩
    dsimp only [γFun]; rw [hrvec, mem_feasibleSet_hyperbolaLeaves_pts]
    have hdiff := hyperbola_branch_nondeg_diff (m := m) (u := (1 - θ) * rx) hlt
    rw [hms, hmt] at hdiff
    have hd2 : 2 * h = √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2) := by dsimp [h, d]; ring
    linarith only [hdiff, hd2]
  · obtain ⟨hrx0, hcases⟩ := hdeg hlt
    rw [show β = beta4 !₂[0, ry] !₂[0, s] !₂[0, t] from
      funext (treeFour_elim (by rw [hR, hrx0, beta4_root]) hX hY)]
    rcases hcases with ⟨hh, hry⟩ | ⟨hh, hry⟩
    · have hd_eq : √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2) = s - t := by
        dsimp [h, d, ε] at hh; linarith only [hh]
      refine joinedIn_hyperbola_vert_seg (w := t) hst' (fun θ hθ ↦ ?_) ?_
      · dsimp only; have hrθ : (1 - θ) * ry + θ * t ≤ t := by nlinarith [hθ.1, hθ.2, hry, hmt]
        rw [abs_of_nonpos (by linarith only [hrθ, hst']),
          abs_of_nonpos (by linarith only [hrθ]), hd_eq]; ring
      · rw [hyperbolaAxisRoot]; congr 1; ext i; fin_cases i <;> simp; linarith only [hd_eq]
    · have hd_eq : √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2) = -(s - t) := by
        dsimp [h, d, ε] at hh; linarith only [hh]
      refine joinedIn_hyperbola_vert_seg (w := s) hst' (fun θ hθ ↦ ?_) ?_
      · dsimp only; have hrθ : s ≤ (1 - θ) * ry + θ * s := by nlinarith [hθ.1, hθ.2, hry, hms]
        rw [abs_of_nonneg (by linarith only [hrθ]),
          abs_of_nonneg (by linarith only [hrθ, hst']), hd_eq]; ring
      · rw [hyperbolaAxisRoot]; congr 1; ext i; fin_cases i <;> simp; linarith only [hd_eq]

/-- The upper-half component `{β ∈ feasibleSet (hyperbolaLeaves a c) | s > t}` is
path-connected when `0 < c < a`. -/
theorem isPathConnected_feasibleSet_hyperbolaLeaves_gt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    IsPathConnected
      (feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 > β (.right .root) 1}) := by
  let Fgt : Set (InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)) :=
    feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 > β (.right .root) 1}
  let Hgt : Set (ℝ × ℝ) := hyperbolaAdmissible a c ∩ {p | p.1 > p.2}
  obtain ⟨hgt0, r0, hr0⟩ := hyperbola_witness_gt hc hca
  have h0_mem : ((0, -a) : ℝ × ℝ) ∈ Hgt := ⟨⟨r0, hr0⟩, hgt0⟩
  refine ⟨hyperbolaLift a c (0, -a), hyperbolaLift_mem h0_mem.1 h0_mem.2, fun β hβ ↦ ?_⟩
  have hp_mem : (β (.left .root) 1, β (.right .root) 1) ∈ Hgt :=
    ⟨feasibleSet_hyperbolaLeaves_param hc hca hβ.1, hβ.2⟩
  have hj1 : JoinedIn Fgt (hyperbolaLift a c (0, -a))
      (hyperbolaLift a c (β (.left .root) 1, β (.right .root) 1)) :=
    (((isPathConnected_hyperbolaAdmissible_gt hc hca).joinedIn (0, -a) h0_mem
      (β (.left .root) 1, β (.right .root) 1) hp_mem).map
      (continuous_hyperbolaLift a c).continuousOn).mono
      fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hyperbolaLift_mem hp.1 hp.2
  exact hj1.trans (joinedIn_hyperbola_branch_gt hc hca hβ.1 hβ.2).symm

private lemma mem_feasibleSet_hyperbolaLeaves_neg (a c : ℝ)
    (β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)) :
    -β ∈ feasibleSet (hyperbolaLeaves a c) ↔ β ∈ feasibleSet (hyperbolaLeaves a c) := by
  simp only [hyperbolaLeaves, mem_feasibleSet_treeFour_iff, Pi.neg_apply]
  have hneg : ∀ r : ℝ, (!₂[-r, 0] : EuclideanSpace ℝ (Fin 2)) = - !₂[r, 0] :=
    fun r ↦ by ext i; fin_cases i <;> simp
  simp only [show ∀ r (u : EuclideanSpace ℝ (Fin 2)), dist (-u) !₂[-r, 0] = dist u !₂[r, 0] from
      fun r u ↦ by rw [hneg, dist_neg_neg],
    show ∀ r (u : EuclideanSpace ℝ (Fin 2)), dist (-u) !₂[r, 0] = dist u !₂[-r, 0] from
      fun r u ↦ by rw [← neg_neg r, hneg, neg_neg, dist_neg_neg], dist_neg_neg]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h2.symm, by linarith⟩

/-- The lower-half component `{β ∈ feasibleSet (hyperbolaLeaves a c) | s < t}` is
path-connected when `0 < c < a`. -/
theorem isPathConnected_feasibleSet_hyperbolaLeaves_lt {a c : ℝ} (hc : 0 < c) (hca : c < a) :
    IsPathConnected
      (feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 < β (.right .root) 1}) := by
  have him : Neg.neg ''
      (feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 > β (.right .root) 1}) =
      feasibleSet (hyperbolaLeaves a c) ∩ {β | β (.left .root) 1 < β (.right .root) 1} := by
    ext β; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨β', ⟨hmem, hgt⟩, rfl⟩
      exact ⟨(mem_feasibleSet_hyperbolaLeaves_neg a c β').2 hmem, by
        simp only [Pi.neg_apply, PiLp.neg_apply]; linarith⟩
    · rintro ⟨hmem, hlt⟩
      refine ⟨-β, ⟨(mem_feasibleSet_hyperbolaLeaves_neg a c β).2 hmem, ?_⟩, neg_neg β⟩
      simp only [Pi.neg_apply, PiLp.neg_apply]; linarith
  rw [← him]; exact (isPathConnected_feasibleSet_hyperbolaLeaves_gt hc hca).image continuous_neg

/-- The parameter inequalities `a < 0`, `0 < c`, and `c < a` are jointly unsatisfiable. -/
theorem section6_hyperbola_param_unsatisfiable (a c : ℝ) (ha : a < 0) (hc : 0 < c)
    (hca : c < a) : False := by linarith

end DisconnectedHyperbola

end Papers.arxiv_2408_11385
