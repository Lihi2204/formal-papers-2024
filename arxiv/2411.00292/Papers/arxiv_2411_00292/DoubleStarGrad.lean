module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import Papers.arxiv_2411_00292.MinVariance
public import Papers.arxiv_2411_00292.QuadProg

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Double Star Minimum Variance and Projected Coordinate Gradient Descent

Formalization of the second half of Subsection 4.1 (`subs:qprog`) of Fallat, Gupta, and Lin
(`arXiv:2411.00292`, `IEPL.tex` lines 1274–1379): the Double Star example on canonical
`SimpleGraph.doubleStar p q` (`IEPL.tex:1274-1320`), Observation `obs:qformmin` directional
formulas (`IEPL.tex:1324-1331`), and the projected coordinate gradient descent algorithm
(`alg:gd`, `IEPL.tex:1333-1350`) with its global convergence theorem (`IEPL.tex:1352-1379`).

## Main declarations

- `doubleStarEdgeEquiv`, `lineGraphM2_doubleStar_apply`: canonical partition of edges of
  `SimpleGraph.doubleStar p q` into `p` left pendant edges, the bridge, and `q` right pendant
  edges, and the $3 \times 3$ block structure of $M_2$.
- `doubleStarInvOne`, `inv_lineGraphM2_mulVec_one_doubleStar`, `isEligible_doubleStar_iff`:
  explicit formula for $M_2^{-1}\mathbf{1}$ and `IsEligible (doubleStar p q) ↔ p * q < 9`.
- `doubleStarFullWeight`, `doubleStarFullWeight_eq_smul_inv_mulVec_one`,
  `doubleStarFullWeight_one_one_ne_inv_mulVec_one`, `doubleStarFullWeight_isMinOn`,
  `minVariance_doubleStar_of_lt`: full-support minimizer $w_{[m]}$, exact scaling relation with
  $M_2^{-1}\mathbf{1}$ (and $P_4$ witness showing the literal unscaled equality at `IEPL.tex:1287`
  requires the factor $k_1 (D / 3)$), attainment in $\mathcal{S}_L^s(G)$, and exact `minVariance`
  when $pq < 9$.
- `doubleStarNonBridgeSupport`, `inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one`,
  `lineGraphM2Off_mulVec_inv_doubleStarNonBridge`, `isSupportEligible_doubleStar_nonBridge`,
  `doubleStarNonBridgeWeight`, `doubleStarNonBridgeWeight_isMinOn`,
  `minVariance_doubleStar_of_ge`, `minVariance_doubleStar`: non-bridge support eligibility, explicit
  $w_\alpha$, and exact `minVariance` when $pq \ge 9$.
- `lineGraphM2_dir_linear`, `lineGraphM2_dir_quad`: Observation `obs:qformmin` directional linear
  and quadratic coefficients (`6` if incident in `G.lineGraph`, `8` otherwise).
- `univ_edgeSet_nonempty_of_edgeFinset_nonempty`, `gdMinGrad`, `gdMinIdx`, `gdEtaCoord`, `gdEta`,
  `gdMaxIdx`, `gdStep`, `gdSeq`: Algorithm `alg:gd`.
- `gdEta_eq_zero_iff`, `gdStep_decrease`, `quadForm_sub_min_ge_two_mul_dotProduct`,
  `gdSeq_tendsto_min`: merit characterization, sufficient decrease, quadratic growth, and global
  convergence of `gdSeq G` to the unique minimizer on `feasibleRegion G`.

## Source correspondence

Corresponds to Subsection 4.1 (`subs:qprog`, lines 1274–1379) of
`IEPL.tex` (`arXiv:2411.00292`).

## Formalization notes

In `IEPL.tex` (`arXiv:2411.00292`, Subsection 4.1, lines 1287–1293), the displayed formula
writes $\mathbf{w}_{[m]} = M_2^{-1}\mathbf{1} = k_1 [\dots]^\top$ with
$k_1 = \frac{p + q + 1}{\frac{5}{3}pq + 3p + 3q + 3}$. While $M_2^{-1}\mathbf{1}$ and the
normalized minimizer $\mathbf{w}_{[m]}$ are positively proportional, the literal first equality
omits the positive normalizing scalar $k_1 (D / 3)$ where $D = 2pq + 9p + 9q + 36$ (specifically,
$\mathbf{w}_{[m]} = k_1 \frac{D}{3} M_2^{-1}\mathbf{1}$, proved in
`doubleStarFullWeight_eq_smul_inv_mulVec_one`, since $\mathbf{1}^\top \mathbf{w}_{[m]} = m$
whereas $\mathbf{1}^\top M_2^{-1}\mathbf{1} = \frac{3m}{k_1 D}$). At $(p, q) = (1, 1)$ (the path
$P_4$, with $D = 56$ and $k_1 = 9/32$), $k_1 (D / 3) = 21/4 \neq 1$, so
`doubleStarFullWeight_one_one_ne_inv_mulVec_one` confirms
`doubleStarFullWeight 1 1 ≠ (lineGraphM2 (SimpleGraph.doubleStar 1 1))⁻¹ *ᵥ 1` (bridge entries
$3/4$ versus $1/7$).
-/

public section

namespace Papers.arxiv_2411_00292

open Filter Finset Matrix SimpleGraph
open scoped Topology

/-! ### Double Star example (`IEPL.tex:1274-1320`) -/

section DoubleStarExample

/-- The bridge edge `{inl none, inr none}` of `SimpleGraph.doubleStar p q`. -/
def doubleStarBridge (p q : ℕ) : (SimpleGraph.doubleStar p q).edgeSet :=
  ⟨s(Sum.inl none, Sum.inr none), by simp⟩

/-- The `i`-th left pendant edge `{inl none, inl (some i)}` of `SimpleGraph.doubleStar p q`. -/
def doubleStarLeftEdge (p q : ℕ) (i : Fin p) : (SimpleGraph.doubleStar p q).edgeSet :=
  ⟨s(Sum.inl none, Sum.inl (some i)), by simp⟩

/-- The `j`-th right pendant edge `{inr none, inr (some j)}` of `SimpleGraph.doubleStar p q`. -/
def doubleStarRightEdge (p q : ℕ) (j : Fin q) : (SimpleGraph.doubleStar p q).edgeSet :=
  ⟨s(Sum.inr none, Sum.inr (some j)), by simp⟩

private lemma doubleStarBridge_ne_left (p q : ℕ) (i : Fin p) :
    doubleStarBridge p q ≠ doubleStarLeftEdge p q i := fun h ↦ by
  rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Sum.inr_ne_inl h2
  · simp at h1

private lemma doubleStarBridge_ne_right (p q : ℕ) (j : Fin q) :
    doubleStarBridge p q ≠ doubleStarRightEdge p q j := fun h ↦ by
  rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1

private lemma doubleStarLeftEdge_ne_right (p q : ℕ) (i : Fin p) (j : Fin q) :
    doubleStarLeftEdge p q i ≠ doubleStarRightEdge p q j := fun h ↦ by
  rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Sum.inl_ne_inr h1

private lemma doubleStarLeftEdge_injective (p q : ℕ) :
    Function.Injective (doubleStarLeftEdge p q) := fun _ _ h ↦ by
  rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Option.some.inj (Sum.inl.inj h2)
  · simp at h1

private lemma doubleStarRightEdge_injective (p q : ℕ) :
    Function.Injective (doubleStarRightEdge p q) := fun _ _ h ↦ by
  rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Option.some.inj (Sum.inr.inj h2)
  · simp at h1

/-- Canonical classification of edges of `SimpleGraph.doubleStar p q` into `p` left pendant edges,
the single bridge edge, and `q` right pendant edges: `Fin p ⊕ Unit ⊕ Fin q ≃ edgeSet`. -/
noncomputable def doubleStarEdgeEquiv (p q : ℕ) :
    (Fin p ⊕ Unit ⊕ Fin q) ≃ (SimpleGraph.doubleStar p q).edgeSet := by
  refine Equiv.ofBijective (fun x ↦ match x with
    | .inl i => doubleStarLeftEdge p q i
    | .inr (.inl ()) => doubleStarBridge p q
    | .inr (.inr j) => doubleStarRightEdge p q j) ⟨fun x y h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases x with i₁ | (⟨⟩ | j₁) <;> rcases y with i₂ | (⟨⟩ | j₂)
    · exact congrArg Sum.inl (doubleStarLeftEdge_injective p q h)
    · exact absurd h.symm (doubleStarBridge_ne_left p q i₁)
    · exact absurd h (doubleStarLeftEdge_ne_right p q i₁ j₂)
    · exact absurd h (doubleStarBridge_ne_left p q i₂)
    · rfl
    · exact absurd h (doubleStarBridge_ne_right p q j₂)
    · exact absurd h.symm (doubleStarLeftEdge_ne_right p q i₂ j₁)
    · exact absurd h.symm (doubleStarBridge_ne_right p q j₁)
    · exact congrArg (fun k ↦ Sum.inr (Sum.inr k)) (doubleStarRightEdge_injective p q h)
  · induction e using Sym2.ind with
    | _ u v =>
      have hadj := (SimpleGraph.doubleStar p q).mem_edgeSet.mp he
      rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;> simp at hadj
      · exact ⟨.inl i', rfl⟩
      · exact ⟨.inr (.inl ()), rfl⟩
      · exact ⟨.inl i, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨.inr (.inl ()), Subtype.ext Sym2.eq_swap⟩
      · exact ⟨.inr (.inr j'), rfl⟩
      · exact ⟨.inr (.inr j), Subtype.ext Sym2.eq_swap⟩

@[simp] theorem doubleStarEdgeEquiv_inl (p q : ℕ) (i : Fin p) :
    doubleStarEdgeEquiv p q (.inl i) = doubleStarLeftEdge p q i := by rfl

@[simp] theorem doubleStarEdgeEquiv_bridge (p q : ℕ) (u : Unit) :
    doubleStarEdgeEquiv p q (.inr (.inl u)) = doubleStarBridge p q := by cases u; rfl

@[simp] theorem doubleStarEdgeEquiv_inr (p q : ℕ) (j : Fin q) :
    doubleStarEdgeEquiv p q (.inr (.inr j)) = doubleStarRightEdge p q j := by rfl

/-- `SimpleGraph.doubleStar p q` has `p + q + 1` edges. -/
theorem card_edgeFinset_doubleStar (p q : ℕ) :
    (SimpleGraph.doubleStar p q).edgeFinset.card = p + q + 1 := by
  have h1 : (SimpleGraph.doubleStar p q).edgeFinset.card =
      Fintype.card (SimpleGraph.doubleStar p q).edgeSet := SimpleGraph.edgeFinset_card
  rw [h1, ← Fintype.card_congr (doubleStarEdgeEquiv p q)]; simp [Fintype.card_sum]; omega

private lemma card_vertices_doubleStar (p q : ℕ) :
    Fintype.card (Option (Fin p) ⊕ Option (Fin q)) = p + q + 2 := by
  simp [Fintype.card_sum, Fintype.card_option]; omega

private lemma doubleStar_lineGraph_adj (p q : ℕ) (x y : Fin p ⊕ Unit ⊕ Fin q) :
    (SimpleGraph.doubleStar p q).lineGraph.Adj
      (doubleStarEdgeEquiv p q x) (doubleStarEdgeEquiv p q y) ↔
      match x, y with
      | .inl i₁, .inl i₂ => i₁ ≠ i₂
      | .inl _, .inr (.inl ()) | .inr (.inl ()), .inl _ => True
      | .inr (.inl ()), .inr (.inr _) | .inr (.inr _), .inr (.inl ()) => True
      | .inr (.inr j₁), .inr (.inr j₂) => j₁ ≠ j₂
      | _, _ => False := by
  rcases x with i₁ | (⟨⟩ | j₁) <;> rcases y with i₂ | (⟨⟩ | j₂) <;>
    simp only [doubleStarEdgeEquiv_inl, doubleStarEdgeEquiv_bridge, doubleStarEdgeEquiv_inr,
      SimpleGraph.lineGraph_adj_iff_exists, iff_true, iff_false]
  · exact ⟨fun ⟨hne, _⟩ h ↦ hne (congrArg _ h), fun hne ↦
      ⟨fun h ↦ hne (doubleStarLeftEdge_injective p q h),
        Sum.inl none, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩
  · exact ⟨(doubleStarBridge_ne_left p q i₁).symm,
      Sum.inl none, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · rintro ⟨_, v, h1, h2⟩
    simp only [doubleStarLeftEdge, doubleStarRightEdge, Sym2.mem_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp at h
  · exact ⟨doubleStarBridge_ne_left p q i₂,
      Sum.inl none, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · rintro ⟨hne, _⟩; exact hne rfl
  · exact ⟨doubleStarBridge_ne_right p q j₂,
      Sum.inr none, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  · rintro ⟨_, v, h1, h2⟩
    simp only [doubleStarRightEdge, doubleStarLeftEdge, Sym2.mem_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp at h
  · exact ⟨(doubleStarBridge_ne_right p q j₁).symm,
      Sum.inr none, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · exact ⟨fun ⟨hne, _⟩ h ↦ hne (congrArg _ h), fun hne ↦
      ⟨fun h ↦ hne (doubleStarRightEdge_injective p q h),
        Sum.inr none, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩

/-- Block structure of $M_2$ for `SimpleGraph.doubleStar p q` (`IEPL.tex:1278-1284`):
$J_p + 3I_p$ on left pendant edges, $4$ on the bridge, $J_q + 3I_q$ on right pendant edges,
$1$ between the bridge and every pendant edge, and $0$ between left and right pendant edges. -/
theorem lineGraphM2_doubleStar_apply (p q : ℕ) (x y : Fin p ⊕ Unit ⊕ Fin q) :
    lineGraphM2 (SimpleGraph.doubleStar p q)
      (doubleStarEdgeEquiv p q x) (doubleStarEdgeEquiv p q y) =
      match x, y with
      | .inl i₁, .inl i₂ => if i₁ = i₂ then 4 else 1
      | .inl _, .inr (.inl ()) | .inr (.inl ()), .inl _ => 1
      | .inr (.inl ()), .inr (.inl ()) => 4
      | .inr (.inl ()), .inr (.inr _) | .inr (.inr _), .inr (.inl ()) => 1
      | .inr (.inr j₁), .inr (.inr j₂) => if j₁ = j₂ then 4 else 1
      | _, _ => 0 := by
  classical
  have h1 : lineGraphM2 (SimpleGraph.doubleStar p q)
      (doubleStarEdgeEquiv p q x) (doubleStarEdgeEquiv p q y) =
      (if x = y then (4 : ℝ) else 0) +
        if (SimpleGraph.doubleStar p q).lineGraph.Adj
          (doubleStarEdgeEquiv p q x) (doubleStarEdgeEquiv p q y) then 1 else 0 := by
    rw [lineGraphM2_apply]; congr 1
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, (doubleStarEdgeEquiv p q).injective.ne hxy]
  rw [h1]; have hadj := doubleStar_lineGraph_adj p q x y
  by_cases hadj_b : (SimpleGraph.doubleStar p q).lineGraph.Adj
      (doubleStarEdgeEquiv p q x) (doubleStarEdgeEquiv p q y)
  · simp only [hadj_b, ↓reduceIte]; have hm := hadj.mp hadj_b
    rcases x with i₁ | (⟨⟩ | j₁) <;> rcases y with i₂ | (⟨⟩ | j₂) <;>
      first | exact False.elim hm | (have hne : _ ≠ _ := hm; simp [hne]) | simp
  · simp only [hadj_b, ↓reduceIte, add_zero]
    rcases x with i₁ | (⟨⟩ | j₁) <;> rcases y with i₂ | (⟨⟩ | j₂)
    · have heq : i₁ = i₂ := by by_contra hne; exact hadj_b (hadj.mpr hne)
      subst heq; simp
    · exact False.elim (hadj_b (hadj.mpr trivial))
    · simp
    · exact False.elim (hadj_b (hadj.mpr trivial))
    · simp
    · exact False.elim (hadj_b (hadj.mpr trivial))
    · simp
    · exact False.elim (hadj_b (hadj.mpr trivial))
    · have heq : j₁ = j₂ := by by_contra hne; exact hadj_b (hadj.mpr hne)
      subst heq; simp

private lemma sum_doubleStarEdgeEquiv {p q : ℕ}
    (f : (SimpleGraph.doubleStar p q).edgeSet → ℝ) :
    (∑ e : (SimpleGraph.doubleStar p q).edgeSet, f e) =
      (∑ i : Fin p, f (doubleStarEdgeEquiv p q (.inl i))) +
        (f (doubleStarEdgeEquiv p q (.inr (.inl ()))) +
          ∑ j : Fin q, f (doubleStarEdgeEquiv p q (.inr (.inr j)))) := by
  rw [← Equiv.sum_comp (doubleStarEdgeEquiv p q) f]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit]

private lemma sum_ite_four_one {n : ℕ} (i : Fin n) :
    (∑ i' : Fin n, if i = i' then (4 : ℝ) else 1) = (n : ℝ) + 3 := by
  have hterm : ∀ i' : Fin n,
      (if i = i' then (4 : ℝ) else 1) = (1 : ℝ) + if i = i' then 3 else 0 := fun i' ↦ by
    by_cases h : i = i'
    · simp [h]; norm_num
    · simp [h]
  simp_rw [hterm, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq]

private noncomputable def doubleStarPiecewise (p q : ℕ) (a b c : ℝ) :
    (SimpleGraph.doubleStar p q).edgeSet → ℝ := fun e ↦
  match (doubleStarEdgeEquiv p q).symm e with
  | .inl _ => a
  | .inr (.inl ()) => b
  | .inr (.inr _) => c

private lemma doubleStarPiecewise_apply_equiv (p q : ℕ) (a b c : ℝ) (x : Fin p ⊕ Unit ⊕ Fin q) :
    doubleStarPiecewise p q a b c (doubleStarEdgeEquiv p q x) =
      match x with | .inl _ => a | .inr (.inl ()) => b | .inr (.inr _) => c := by
  dsimp only [doubleStarPiecewise]; rw [(doubleStarEdgeEquiv p q).symm_apply_apply x]

private lemma sum_doubleStarPiecewise (p q : ℕ) (a b c : ℝ) :
    ∑ e : (SimpleGraph.doubleStar p q).edgeSet, doubleStarPiecewise p q a b c e =
      (p : ℝ) * a + (b + (q : ℝ) * c) := by
  rw [sum_doubleStarEdgeEquiv]; simp_rw [doubleStarPiecewise_apply_equiv]
  simp [nsmul_eq_mul]

private lemma mulVec_doubleStarPiecewise (p q : ℕ) (a b c : ℝ) (x : Fin p ⊕ Unit ⊕ Fin q) :
    (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ doubleStarPiecewise p q a b c)
      (doubleStarEdgeEquiv p q x) =
      match x with
      | .inl _ => ((p : ℝ) + 3) * a + b
      | .inr (.inl ()) => (p : ℝ) * a + (4 * b + (q : ℝ) * c)
      | .inr (.inr _) => b + ((q : ℝ) + 3) * c := by
  simp only [mulVec, dotProduct]
  rw [sum_doubleStarEdgeEquiv (fun y ↦
    lineGraphM2 (SimpleGraph.doubleStar p q) (doubleStarEdgeEquiv p q x) y *
      doubleStarPiecewise p q a b c y)]
  simp_rw [lineGraphM2_doubleStar_apply, doubleStarPiecewise_apply_equiv]
  rcases x with i | (⟨⟩ | j)
  · simp_rw [← Finset.sum_mul, sum_ite_four_one i]; simp
  · simp [nsmul_eq_mul]
  · simp_rw [← Finset.sum_mul, sum_ite_four_one j]; simp

/-- Explicit solution vector `u = M₂⁻¹ 1` for `SimpleGraph.doubleStar p q`, with entries
`3(q + 3) / D`, `(9 - pq) / D`, and `3(p + 3) / D` where `D = 2pq + 9p + 9q + 36`
(`IEPL.tex:1287-1293`). -/
noncomputable def doubleStarInvOne (p q : ℕ) : (SimpleGraph.doubleStar p q).edgeSet → ℝ :=
  let D : ℝ := 2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36
  doubleStarPiecewise p q (3 * ((q : ℝ) + 3) / D) ((9 - (p : ℝ) * (q : ℝ)) / D)
    (3 * ((p : ℝ) + 3) / D)

/-- Definitional equation for `doubleStarInvOne`. -/
theorem doubleStarInvOne_def (p q : ℕ) :
    doubleStarInvOne p q = fun e ↦
      let D : ℝ := 2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36
      match (doubleStarEdgeEquiv p q).symm e with
      | .inl _ => 3 * ((q : ℝ) + 3) / D
      | .inr (.inl ()) => (9 - (p : ℝ) * (q : ℝ)) / D
      | .inr (.inr _) => 3 * ((p : ℝ) + 3) / D := by rfl

private lemma mulVec_doubleStarInvOne (p q : ℕ) :
    lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ doubleStarInvOne p q = 1 := by
  let D : ℝ := 2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36
  have hD_pos : 0 < D := by positivity
  ext e; obtain ⟨x, rfl⟩ := (doubleStarEdgeEquiv p q).surjective e
  change (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ doubleStarPiecewise p q _ _ _) _ = 1
  rw [mulVec_doubleStarPiecewise]
  rcases x with _ | (⟨⟩ | _) <;> field_simp [hD_pos.ne'] <;> ring

/-- Explicit formula for `M₂⁻¹ 1` on `SimpleGraph.doubleStar p q`. -/
theorem inv_lineGraphM2_mulVec_one_doubleStar (p q : ℕ) :
    (lineGraphM2 (SimpleGraph.doubleStar p q))⁻¹ *ᵥ 1 = doubleStarInvOne p q := by
  have hunit : IsUnit (lineGraphM2 (SimpleGraph.doubleStar p q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_lineGraphM2 (SimpleGraph.doubleStar p q))
  have h := congrArg ((lineGraphM2 (SimpleGraph.doubleStar p q))⁻¹ *ᵥ ·)
    (mulVec_doubleStarInvOne p q)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h
  exact h.symm

/-- Double Star example (`IEPL.tex:1295`): `SimpleGraph.doubleStar p q` is eligible iff
`p * q < 9`. -/
theorem isEligible_doubleStar_iff (p q : ℕ) :
    IsEligible (SimpleGraph.doubleStar p q) ↔ p * q < 9 := by
  rw [isEligible_iff, inv_lineGraphM2_mulVec_one_doubleStar]
  set D : ℝ := 2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36
  have hD_pos : 0 < D := by positivity
  constructor
  · intro h
    have hbr := h (doubleStarEdgeEquiv p q (.inr (.inl ())))
    change 0 < doubleStarPiecewise p q _ _ _ _ at hbr
    rw [doubleStarPiecewise_apply_equiv] at hbr
    have hnum : 0 < 9 - (p : ℝ) * (q : ℝ) := (div_pos_iff_of_pos_right hD_pos).mp hbr
    have hcast : ((p * q : ℕ) : ℝ) < (9 : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  · intro hpq e
    obtain ⟨x, rfl⟩ := (doubleStarEdgeEquiv p q).surjective e
    change 0 < doubleStarPiecewise p q _ _ _ _
    rw [doubleStarPiecewise_apply_equiv]
    rcases x with _ | (⟨⟩ | _)
    · exact div_pos (by positivity) hD_pos
    · have hcast : (p : ℝ) * (q : ℝ) < 9 := by exact_mod_cast hpq
      exact div_pos (by linarith) hD_pos
    · exact div_pos (by positivity) hD_pos

/-- The full-support weight vector `w_{[m]}` for `SimpleGraph.doubleStar p q`
(`IEPL.tex:1287-1293`): `k₁ * (q + 3)` on left pendant edges, `k₁ * (9 - pq) / 3` on the bridge,
and `k₁ * (p + 3)` on right pendant edges, where
`k₁ = (p + q + 1) / ((5/3) pq + 3p + 3q + 3)`. -/
noncomputable def doubleStarFullWeight (p q : ℕ) : (SimpleGraph.doubleStar p q).edgeSet → ℝ :=
  let k₁ : ℝ := ((p : ℝ) + (q : ℝ) + 1) /
    ((5 / 3 : ℝ) * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ) + 3)
  doubleStarPiecewise p q (k₁ * ((q : ℝ) + 3)) (k₁ * ((9 - (p : ℝ) * (q : ℝ)) / 3))
    (k₁ * ((p : ℝ) + 3))

/-- Definitional equation for `doubleStarFullWeight`. -/
theorem doubleStarFullWeight_def (p q : ℕ) :
    doubleStarFullWeight p q = fun e ↦
      let k₁ : ℝ := ((p : ℝ) + (q : ℝ) + 1) /
        ((5 / 3 : ℝ) * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ) + 3)
      match (doubleStarEdgeEquiv p q).symm e with
      | .inl _ => k₁ * ((q : ℝ) + 3)
      | .inr (.inl ()) => k₁ * ((9 - (p : ℝ) * (q : ℝ)) / 3)
      | .inr (.inr _) => k₁ * ((p : ℝ) + 3) := by rfl

/-- Exact positive scaling relation between `doubleStarFullWeight p q` (`w_{[m]}`) and
`M₂⁻¹ 1` on `SimpleGraph.doubleStar p q` (`IEPL.tex:1287-1293`):
`w_{[m]} = (k₁ * (D / 3)) • (M₂⁻¹ 1)`, where `D = 2pq + 9p + 9q + 36` and
`k₁ = (p + q + 1) / ((5/3) pq + 3p + 3q + 3)`. -/
theorem doubleStarFullWeight_eq_smul_inv_mulVec_one (p q : ℕ) :
    doubleStarFullWeight p q =
      ((((p : ℝ) + (q : ℝ) + 1) /
          ((5 / 3 : ℝ) * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ) + 3)) *
        ((2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36) / 3)) •
        ((lineGraphM2 (SimpleGraph.doubleStar p q))⁻¹ *ᵥ
          (1 : (SimpleGraph.doubleStar p q).edgeSet → ℝ)) := by
  set D : ℝ := 2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36
  set k₁ : ℝ := ((p : ℝ) + (q : ℝ) + 1) /
    ((5 / 3 : ℝ) * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ) + 3)
  have hD_pos : 0 < D := by positivity
  rw [inv_lineGraphM2_mulVec_one_doubleStar]
  ext e; obtain ⟨x, rfl⟩ := (doubleStarEdgeEquiv p q).surjective e
  simp only [Pi.smul_apply, smul_eq_mul]
  change doubleStarPiecewise p q (k₁ * ((q : ℝ) + 3))
    (k₁ * ((9 - (p : ℝ) * (q : ℝ)) / 3)) (k₁ * ((p : ℝ) + 3)) _ =
    k₁ * (D / 3) * doubleStarPiecewise p q (3 * ((q : ℝ) + 3) / D)
      ((9 - (p : ℝ) * (q : ℝ)) / D) (3 * ((p : ℝ) + 3) / D) _
  rw [doubleStarPiecewise_apply_equiv, doubleStarPiecewise_apply_equiv]
  rcases x with _ | (⟨⟩ | _) <;> field_simp [hD_pos.ne']

/-- Concrete witness at `(p, q) = (1, 1)` (the path `P_4`) showing that the literal display
`w_{[m]} = M₂⁻¹ 1` at `IEPL.tex:1287` omits the normalizing scalar `k₁ * (D / 3)`: here
`k₁ = 9 / 32` and `D = 56`, so `k₁ * (D / 3) = 21 / 4 ≠ 1`, and on the bridge edge
`doubleStarFullWeight 1 1` equals `3 / 4` whereas `M₂⁻¹ 1` equals `1 / 7`. See
`doubleStarFullWeight_eq_smul_inv_mulVec_one` for the exact positive scaling relation. -/
theorem doubleStarFullWeight_one_one_ne_inv_mulVec_one :
    doubleStarFullWeight 1 1 ≠
      (lineGraphM2 (SimpleGraph.doubleStar 1 1))⁻¹ *ᵥ
        (1 : (SimpleGraph.doubleStar 1 1).edgeSet → ℝ) := by
  intro h
  have hbridge := congrFun h (doubleStarBridge 1 1)
  rw [inv_lineGraphM2_mulVec_one_doubleStar, ← doubleStarEdgeEquiv_bridge 1 1 ()] at hbridge
  dsimp only [doubleStarFullWeight, doubleStarInvOne] at hbridge
  rw [doubleStarPiecewise_apply_equiv, doubleStarPiecewise_apply_equiv] at hbridge
  dsimp only at hbridge
  norm_num at hbridge

/-- The non-bridge edge support `α = E(K_{1,p}) ∪ E(K_{1,q})` of `SimpleGraph.doubleStar p q`. -/
noncomputable def doubleStarNonBridgeSupport (p q : ℕ) :
    Finset (SimpleGraph.doubleStar p q).edgeSet :=
  Finset.univ.erase (doubleStarBridge p q)

/-- Definitional equation for `doubleStarNonBridgeSupport`. -/
theorem doubleStarNonBridgeSupport_def (p q : ℕ) :
    doubleStarNonBridgeSupport p q = Finset.univ.erase (doubleStarBridge p q) := by rfl

private lemma sum_doubleStarNonBridgeSupport_eq_univ (p q : ℕ)
    (f : (SimpleGraph.doubleStar p q).edgeSet → ℝ) (hbr : f (doubleStarBridge p q) = 0) :
    (∑ b : doubleStarNonBridgeSupport p q, f b.1) = ∑ b, f b := by
  rw [Finset.sum_coe_sort (doubleStarNonBridgeSupport p q) f]
  refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ ?_
  have hb_eq : b = doubleStarBridge p q := by simpa [doubleStarNonBridgeSupport] using hb
  rw [hb_eq, hbr]

/-- The non-bridge weight vector `w_α` for `SimpleGraph.doubleStar p q` (`IEPL.tex:1311-1317`):
`k₂ * (q + 3)` on left pendant edges, `0` on the bridge, and `k₂ * (p + 3)` on right pendant
edges, where `k₂ = (p + q + 1) / (2pq + 3p + 3q)`. -/
noncomputable def doubleStarNonBridgeWeight (p q : ℕ) :
    (SimpleGraph.doubleStar p q).edgeSet → ℝ :=
  let k₂ : ℝ := ((p : ℝ) + (q : ℝ) + 1) /
    (2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ))
  doubleStarPiecewise p q (k₂ * ((q : ℝ) + 3)) 0 (k₂ * ((p : ℝ) + 3))

/-- Definitional equation for `doubleStarNonBridgeWeight`. -/
theorem doubleStarNonBridgeWeight_def (p q : ℕ) :
    doubleStarNonBridgeWeight p q = fun e ↦
      let k₂ : ℝ := ((p : ℝ) + (q : ℝ) + 1) /
        (2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ))
      match (doubleStarEdgeEquiv p q).symm e with
      | .inl _ => k₂ * ((q : ℝ) + 3)
      | .inr (.inl ()) => 0
      | .inr (.inr _) => k₂ * ((p : ℝ) + 3) := by rfl

/-- Double Star example (`IEPL.tex:1287-1295, 1319`): when `p * q < 9`, `doubleStarFullWeight p q`
is entrywise strictly positive, lies in `feasibleRegion (SimpleGraph.doubleStar p q)`, and
minimizes `w ↦ wᵀ M₂ w`. -/
theorem doubleStarFullWeight_isMinOn (p q : ℕ) (hpq : p * q < 9) :
    doubleStarFullWeight p q ∈ feasibleRegion (SimpleGraph.doubleStar p q) ∧
      (∀ e, 0 < doubleStarFullWeight p q e) ∧
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ x))
        (feasibleRegion (SimpleGraph.doubleStar p q)) (doubleStarFullWeight p q) := by
  set G := SimpleGraph.doubleStar p q
  set D : ℝ := 2 * (p : ℝ) * (q : ℝ) + 9 * (p : ℝ) + 9 * (q : ℝ) + 36
  set S : ℝ := (5 / 3 : ℝ) * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ) + 3
  set k₁ : ℝ := ((p : ℝ) + (q : ℝ) + 1) / S
  have hS_pos : 0 < S := by positivity
  have hk₁_pos : 0 < k₁ := div_pos (by positivity) hS_pos
  have hpq_r : (p : ℝ) * (q : ℝ) < 9 := by exact_mod_cast hpq
  have hpos : ∀ e : G.edgeSet, 0 < doubleStarFullWeight p q e := fun e ↦ by
    obtain ⟨x, rfl⟩ := (doubleStarEdgeEquiv p q).surjective e
    change 0 < doubleStarPiecewise p q (k₁ * ((q : ℝ) + 3))
      (k₁ * ((9 - (p : ℝ) * (q : ℝ)) / 3)) (k₁ * ((p : ℝ) + 3)) _
    rw [doubleStarPiecewise_apply_equiv]
    rcases x with _ | (⟨⟩ | _)
    · exact mul_pos hk₁_pos (by positivity)
    · exact mul_pos hk₁_pos (by linarith)
    · exact mul_pos hk₁_pos (by positivity)
  have hmem : doubleStarFullWeight p q ∈ feasibleRegion G := by
    rw [mem_feasibleRegion_iff, card_edgeFinset_doubleStar]
    refine ⟨?_, fun e ↦ (hpos e).le⟩
    change ∑ e, doubleStarPiecewise p q (k₁ * ((q : ℝ) + 3))
      (k₁ * ((9 - (p : ℝ) * (q : ℝ)) / 3)) (k₁ * ((p : ℝ) + 3)) e = _
    rw [sum_doubleStarPiecewise]; push_cast
    have hsum : (p : ℝ) * (k₁ * ((q : ℝ) + 3)) +
        (k₁ * ((9 - (p : ℝ) * (q : ℝ)) / 3) + (q : ℝ) * (k₁ * ((p : ℝ) + 3))) = k₁ * S := by
      dsimp only [S]; ring
    rw [hsum]; exact div_mul_cancel₀ _ hS_pos.ne'
  have hprop : doubleStarFullWeight p q = (k₁ * (D / 3)) • doubleStarInvOne p q := by
    rw [← inv_lineGraphM2_mulVec_one_doubleStar]
    exact doubleStarFullWeight_eq_smul_inv_mulVec_one p q
  have hM : lineGraphM2 G *ᵥ doubleStarFullWeight p q = (k₁ * (D / 3)) • (1 : G.edgeSet → ℝ) := by
    rw [hprop, Matrix.mulVec_smul, mulVec_doubleStarInvOne]
  have hloc : IsLocalMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G)
      (doubleStarFullWeight p q) := by
    rw [isLocalMinOn_feasibleRegion_iff_kkt G hmem]; intro i j _; rw [hM]; simp
  exact ⟨hmem, hpos, (isMinOn_iff_isLocalMinOn_of_posDef (posDef_lineGraphM2 G)
    (convex_feasibleRegion G) hmem).mpr hloc⟩

/-- Explicit formula for `M₂[α]⁻¹ 1` on the non-bridge support `α = doubleStarNonBridgeSupport p q`
(`IEPL.tex:1297-1301`): `1 / (p + 3)` on left pendant edges and `1 / (q + 3)` on right pendant
edges. -/
theorem inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one (p q : ℕ)
    (e : doubleStarNonBridgeSupport p q) :
    ((lineGraphM2Sub (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q))⁻¹ *ᵥ
      (1 : doubleStarNonBridgeSupport p q → ℝ)) e =
      match (doubleStarEdgeEquiv p q).symm e.1 with
      | .inl _ => 1 / ((p : ℝ) + 3)
      | .inr (.inl ()) => 0
      | .inr (.inr _) => 1 / ((q : ℝ) + 3) := by
  let v := doubleStarPiecewise p q (1 / ((p : ℝ) + 3)) 0 (1 / ((q : ℝ) + 3))
  let u : doubleStarNonBridgeSupport p q → ℝ := fun a ↦ v a.1
  suffices hmul : lineGraphM2Sub (SimpleGraph.doubleStar p q)
      (doubleStarNonBridgeSupport p q) *ᵥ u = 1 by
    have hunit : IsUnit (lineGraphM2Sub (SimpleGraph.doubleStar p q)
        (doubleStarNonBridgeSupport p q)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_lineGraphM2Sub (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q))
    have h := congrArg ((lineGraphM2Sub (SimpleGraph.doubleStar p q)
      (doubleStarNonBridgeSupport p q))⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h
    exact congrFun h.symm e
  have hv_br : v (doubleStarBridge p q) = 0 := by
    change doubleStarPiecewise p q _ _ _ (doubleStarEdgeEquiv p q (.inr (.inl ()))) = 0
    rw [doubleStarPiecewise_apply_equiv]
  ext ⟨a, ha⟩
  simp only [mulVec, dotProduct, lineGraphM2Sub_apply, Pi.one_apply, u]
  rw [sum_doubleStarNonBridgeSupport_eq_univ p q
    (fun b ↦ lineGraphM2 (SimpleGraph.doubleStar p q) a b * v b) (by simp [hv_br])]
  obtain ⟨xa, rfl⟩ := (doubleStarEdgeEquiv p q).surjective a
  have hxa_ne : xa ≠ .inr (.inl ()) := by rintro rfl; simp [doubleStarNonBridgeSupport] at ha
  change (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ v) (doubleStarEdgeEquiv p q xa) = 1
  rw [mulVec_doubleStarPiecewise]
  rcases xa with _ | (⟨⟩ | _)
  · have hp3 : (p : ℝ) + 3 ≠ 0 := by positivity
    simp only [add_zero]; field_simp [hp3]
  · exact absurd rfl hxa_ne
  · have hq3 : (q : ℝ) + 3 ≠ 0 := by positivity
    simp only [zero_add]; field_simp [hq3]

/-- Explicit formula for `M₂(α] M₂[α]⁻¹ 1` on `α = doubleStarNonBridgeSupport p q`
(`IEPL.tex:1305-1308`): equals `p / (p + 3) + q / (q + 3)`. -/
theorem lineGraphM2Off_mulVec_inv_doubleStarNonBridge (p q : ℕ)
    (i : {e : (SimpleGraph.doubleStar p q).edgeSet // e ∉ doubleStarNonBridgeSupport p q}) :
    (lineGraphM2Off (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q) *ᵥ
      ((lineGraphM2Sub (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q))⁻¹ *ᵥ
        (1 : doubleStarNonBridgeSupport p q → ℝ))) i =
      (p : ℝ) / ((p : ℝ) + 3) + (q : ℝ) / ((q : ℝ) + 3) := by
  let v := doubleStarPiecewise p q (1 / ((p : ℝ) + 3)) 0 (1 / ((q : ℝ) + 3))
  have hv_br : v (doubleStarBridge p q) = 0 := by
    change doubleStarPiecewise p q _ _ _ (doubleStarEdgeEquiv p q (.inr (.inl ()))) = 0
    rw [doubleStarPiecewise_apply_equiv]
  have hi_eq : i.1 = doubleStarBridge p q := by simpa [doubleStarNonBridgeSupport] using i.2
  have hlhs : (lineGraphM2Off (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q) *ᵥ
      ((lineGraphM2Sub (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q))⁻¹ *ᵥ
        (1 : doubleStarNonBridgeSupport p q → ℝ))) i =
      ∑ b : doubleStarNonBridgeSupport p q,
        lineGraphM2 (SimpleGraph.doubleStar p q) (doubleStarBridge p q) b.1 * v b.1 := by
    rw [mulVec, dotProduct]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [lineGraphM2Off_apply, hi_eq, inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one]
    rfl
  rw [hlhs, sum_doubleStarNonBridgeSupport_eq_univ p q
    (fun b ↦ lineGraphM2 (SimpleGraph.doubleStar p q) (doubleStarBridge p q) b * v b)
    (by simp [hv_br]), ← doubleStarEdgeEquiv_bridge p q ()]
  change (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ v)
    (doubleStarEdgeEquiv p q (.inr (.inl ()))) = _
  rw [mulVec_doubleStarPiecewise]; ring

/-- The non-bridge edge set `α = E(K_{1,p}) ∪ E(K_{1,q})` of `SimpleGraph.doubleStar p q` is
eligible whenever `9 ≤ p * q` (`IEPL.tex:1295-1309`). -/
theorem isSupportEligible_doubleStar_nonBridge (p q : ℕ) (hpq : 9 ≤ p * q) :
    IsSupportEligible (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q) := by
  have hp_pos : 0 < p := by
    by_contra hp0; have : p = 0 := Nat.eq_zero_of_not_pos hp0; subst this; simp at hpq
  rw [isSupportEligible_iff]
  refine ⟨⟨doubleStarLeftEdge p q ⟨0, hp_pos⟩, ?_⟩, fun b ↦ ?_, fun i ↦ ?_⟩
  · simp [doubleStarNonBridgeSupport, (doubleStarBridge_ne_left p q ⟨0, hp_pos⟩).symm]
  · rw [inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one]
    rcases b with ⟨e, he⟩; obtain ⟨x, rfl⟩ := (doubleStarEdgeEquiv p q).surjective e
    rw [(doubleStarEdgeEquiv p q).symm_apply_apply]
    rcases x with _ | (⟨⟩ | _)
    · positivity
    · simp [doubleStarNonBridgeSupport] at he
    · positivity
  · rw [lineGraphM2Off_mulVec_inv_doubleStarNonBridge]
    have hpq_r : (9 : ℝ) ≤ (p : ℝ) * (q : ℝ) := by exact_mod_cast hpq
    have hp3 : (0 : ℝ) < (p : ℝ) + 3 := by positivity
    have hq3 : (0 : ℝ) < (q : ℝ) + 3 := by positivity
    rw [div_add_div _ _ hp3.ne' hq3.ne', le_div_iff₀ (mul_pos hp3 hq3)]; nlinarith

/-- Double Star example (`IEPL.tex:1309-1319`): when `9 ≤ p * q`, `doubleStarNonBridgeWeight p q`
equals `supportWeight (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q)`, lies in
`feasibleRegion (SimpleGraph.doubleStar p q)`, and minimizes `w ↦ wᵀ M₂ w`. -/
theorem doubleStarNonBridgeWeight_isMinOn (p q : ℕ) (hpq : 9 ≤ p * q) :
    doubleStarNonBridgeWeight p q =
      supportWeight (SimpleGraph.doubleStar p q) (doubleStarNonBridgeSupport p q) ∧
    doubleStarNonBridgeWeight p q ∈ feasibleRegion (SimpleGraph.doubleStar p q) ∧
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ x))
        (feasibleRegion (SimpleGraph.doubleStar p q)) (doubleStarNonBridgeWeight p q) := by
  let G := SimpleGraph.doubleStar p q
  let α := doubleStarNonBridgeSupport p q
  let φ := doubleStarEdgeEquiv p q
  let v := doubleStarPiecewise p q (1 / ((p : ℝ) + 3)) 0 (1 / ((q : ℝ) + 3))
  have hE : G.edgeFinset.Nonempty :=
    ⟨(doubleStarBridge p q).1, G.mem_edgeFinset.mpr (doubleStarBridge p q).2⟩
  obtain ⟨hs_mem, _, hs_min⟩ :=
    supportWeight_isMinOn G hE (isSupportEligible_doubleStar_nonBridge p q hpq)
  have hpq_r : (9 : ℝ) ≤ (p : ℝ) * (q : ℝ) := by exact_mod_cast hpq
  have hp3 : (0 : ℝ) < (p : ℝ) + 3 := by positivity
  have hq3 : (0 : ℝ) < (q : ℝ) + 3 := by positivity
  have hS₂_pos : 0 < 2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  have hv_br : v (doubleStarBridge p q) = 0 := by
    change doubleStarPiecewise p q _ _ _ (doubleStarEdgeEquiv p q (.inr (.inl ()))) = 0
    rw [doubleStarPiecewise_apply_equiv]
  have hdenom : (1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) =
      (2 * (p : ℝ) * (q : ℝ) + 3 * (p : ℝ) + 3 * (q : ℝ)) /
        (((p : ℝ) + 3) * ((q : ℝ) + 3)) := by
    have hd1 : (1 : α → ℝ) ⬝ᵥ ((lineGraphM2Sub G α)⁻¹ *ᵥ (1 : α → ℝ)) = ∑ b : α, v b.1 := by
      simp only [dotProduct, Pi.one_apply, one_mul]
      exact Finset.sum_congr rfl fun b _ ↦ inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one p q b
    rw [hd1, sum_doubleStarNonBridgeSupport_eq_univ p q v hv_br, sum_doubleStarPiecewise]
    field_simp [hp3.ne', hq3.ne']; ring
  have heq : doubleStarNonBridgeWeight p q = supportWeight G α := by
    ext e; obtain ⟨x, rfl⟩ := φ.surjective e
    change doubleStarPiecewise p q _ 0 _ (φ x) = supportWeight G α (φ x)
    rw [doubleStarPiecewise_apply_equiv]
    rcases x with i | (⟨⟩ | j)
    · have hmem : φ (.inl i) ∈ α := by
        simp [α, φ, doubleStarNonBridgeSupport, (doubleStarBridge_ne_left p q i).symm]
      rw [supportWeight_apply_of_mem G hmem, card_edgeFinset_doubleStar, hdenom,
        inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one, φ.symm_apply_apply]
      push_cast; field_simp [hp3.ne', hq3.ne', hS₂_pos.ne']
    · have hnmem : φ (.inr (.inl ())) ∉ α := by simp [α, φ, doubleStarNonBridgeSupport]
      rw [supportWeight_apply_of_not_mem G hnmem]
    · have hmem : φ (.inr (.inr j)) ∈ α := by
        simp [α, φ, doubleStarNonBridgeSupport, (doubleStarBridge_ne_right p q j).symm]
      rw [supportWeight_apply_of_mem G hmem, card_edgeFinset_doubleStar, hdenom,
        inv_lineGraphM2Sub_doubleStarNonBridge_mulVec_one, φ.symm_apply_apply]
      push_cast; field_simp [hp3.ne', hq3.ne', hS₂_pos.ne']
  rw [heq]; exact ⟨rfl, hs_mem, hs_min⟩

private lemma minVariance_eq_quadForm_of_isMinOn {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    {w : G.edgeSet → ℝ} (hw_mem : w ∈ feasibleRegion G)
    (hw_min : IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w) :
    minVariance G =
      (w ⬝ᵥ (lineGraphM2 G *ᵥ w)) / ((Fintype.card V - 1 : ℕ) : ℝ) -
        (2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)) ^ 2 := by
  set d : ℝ := ((Fintype.card V - 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  set c : ℝ := (2 * (G.edgeFinset.card : ℝ) / d) ^ 2
  set target : ℝ := (w ⬝ᵥ (lineGraphM2 G *ᵥ w)) / d - c
  have hle : ∀ B : Matrix V V ℝ, MemSizeNormGenLaplacian G B → target ≤ lapVar B := fun B hB ↦ by
    obtain ⟨hgen, htr⟩ := memSizeNormGenLaplacian_iff.mp hB
    obtain ⟨wB, hwB_pos, rfl⟩ := (memGenLaplacian_iff_exists_pos_weight G B).mp hgen
    have hwB_mem : wB ∈ feasibleRegion G := by
      rw [mem_feasibleRegion_iff]
      refine ⟨?_, fun e ↦ (hwB_pos e).le⟩
      rw [trace_weightedLaplacian] at htr; linarith
    have hq : w ⬝ᵥ (lineGraphM2 G *ᵥ w) ≤ wB ⬝ᵥ (lineGraphM2 G *ᵥ wB) := hw_min hwB_mem
    rw [lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn hB, trace_weightedLaplacian_sq]
    change target ≤ (wB ⬝ᵥ (lineGraphM2 G *ᵥ wB)) / d - c
    linarith [div_le_div_of_nonneg_right hq hd_pos.le]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (minVariance_def G ▸ le_csInf ⟨_, _, lapMatrix_memSizeNormGenLaplacian G, rfl⟩
      (by rintro _ ⟨B, hB, rfl⟩; exact hle B hB))
  have hcont : Continuous fun x : G.edgeSet → ℝ ↦ (x ⬝ᵥ (lineGraphM2 G *ᵥ x)) / d - c :=
    ((continuous_quadForm (lineGraphM2 G)).div_const d).sub continuous_const
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) • w + t • (1 : G.edgeSet → ℝ)) (𝓝 0) (𝓝 w) := by
    have hc : Continuous fun t : ℝ ↦ (1 - t) • w + t • (1 : G.edgeSet → ℝ) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa using hc.tendsto (0 : ℝ)
  obtain ⟨r, hr_pos, hr_spec⟩ := (Metric.tendsto_nhds_nhds.mp ((hcont.tendsto w).comp htend)) δ hδ
  set ε : ℝ := min (1 / 2 : ℝ) (r / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hr_pos)
  have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_r : Dist.dist ε (0 : ℝ) < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  let wε : G.edgeSet → ℝ := (1 - ε) • w + ε • (1 : G.edgeSet → ℝ)
  have hwε_mem : wε ∈ feasibleRegion G :=
    (convex_feasibleRegion G) hw_mem (one_mem_feasibleRegion G) (by linarith) hε_pos.le (by ring)
  have hwε_pos : ∀ e : G.edgeSet, 0 < wε e := fun e ↦ by
    have hw_nn : 0 ≤ w e := ((mem_feasibleRegion_iff G).mp hw_mem).2 e
    simp only [wε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]; nlinarith
  have hAε := weightedLaplacian_memSizeNormGenLaplacian G hwε_pos
    ((mem_feasibleRegion_iff G).mp hwε_mem).1
  have hmv_le : minVariance G ≤ lapVar (weightedLaplacian G wε) := minVariance_def G ▸
    csInf_le ⟨0, fun _ ⟨B, _, h⟩ ↦ h ▸ lapVar_nonneg B⟩ ⟨_, hAε, rfl⟩
  have hvarε : lapVar (weightedLaplacian G wε) = (wε ⬝ᵥ (lineGraphM2 G *ᵥ wε)) / d - c := by
    rw [lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn hAε, trace_weightedLaplacian_sq]
  have hclose := hr_spec hε_lt_r
  change Dist.dist ((wε ⬝ᵥ (lineGraphM2 G *ᵥ wε)) / d - c) target < δ at hclose
  rw [Real.dist_eq] at hclose
  linarith [(abs_lt.mp hclose).2, hmv_le, hvarε]

private lemma minVariance_doubleStar_of_isMinOn {p q : ℕ}
    {w : (SimpleGraph.doubleStar p q).edgeSet → ℝ}
    (hw_mem : w ∈ feasibleRegion (SimpleGraph.doubleStar p q))
    (hw_min : IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ x))
      (feasibleRegion (SimpleGraph.doubleStar p q)) w) :
    minVariance (SimpleGraph.doubleStar p q) =
      (w ⬝ᵥ (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ w)) / ((p + q + 1 : ℕ) : ℝ) -
        (2 : ℝ) ^ 2 := by
  have hn : 2 ≤ Fintype.card (Option (Fin p) ⊕ Option (Fin q)) := by
    rw [card_vertices_doubleStar]; omega
  have hcard_sub : Fintype.card (Option (Fin p) ⊕ Option (Fin q)) - 1 = p + q + 1 := by
    rw [card_vertices_doubleStar]; omega
  rw [minVariance_eq_quadForm_of_isMinOn hn hw_mem hw_min, hcard_sub, card_edgeFinset_doubleStar]
  have hm_ne : ((p + q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm_ne]

/-- Connection to `minVariance` (`IEPL.tex:1319`, case `pq < 9`): when `p * q < 9`, the minimum
variance of `SimpleGraph.doubleStar p q` is achieved by the generalized Laplacian
`weightedLaplacian (doubleStar p q) (doubleStarFullWeight p q) ∈ S_L^s(doubleStar p q)`. -/
theorem minVariance_doubleStar_of_lt (p q : ℕ) (hpq : p * q < 9) :
    MemSizeNormGenLaplacian (SimpleGraph.doubleStar p q)
      (weightedLaplacian (SimpleGraph.doubleStar p q) (doubleStarFullWeight p q)) ∧
    minVariance (SimpleGraph.doubleStar p q) =
      lapVar (weightedLaplacian (SimpleGraph.doubleStar p q) (doubleStarFullWeight p q)) ∧
    minVariance (SimpleGraph.doubleStar p q) =
      (doubleStarFullWeight p q ⬝ᵥ
        (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ doubleStarFullWeight p q)) /
        ((p + q + 1 : ℕ) : ℝ) - (2 : ℝ) ^ 2 := by
  obtain ⟨hw_mem, hw_pos, hw_min⟩ := doubleStarFullWeight_isMinOn p q hpq
  have hA : MemSizeNormGenLaplacian (SimpleGraph.doubleStar p q)
      (weightedLaplacian (SimpleGraph.doubleStar p q) (doubleStarFullWeight p q)) :=
    weightedLaplacian_memSizeNormGenLaplacian _ hw_pos ((mem_feasibleRegion_iff _).mp hw_mem).1
  have hn : 2 ≤ Fintype.card (Option (Fin p) ⊕ Option (Fin q)) := by
    rw [card_vertices_doubleStar]; omega
  have hvar : lapVar (weightedLaplacian (SimpleGraph.doubleStar p q) (doubleStarFullWeight p q)) =
      (doubleStarFullWeight p q ⬝ᵥ
        (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ doubleStarFullWeight p q)) /
        ((Fintype.card (Option (Fin p) ⊕ Option (Fin q)) - 1 : ℕ) : ℝ) -
      (2 * ((SimpleGraph.doubleStar p q).edgeFinset.card : ℝ) /
        ((Fintype.card (Option (Fin p) ⊕ Option (Fin q)) - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [lapVar_eq_trace_sq_div_sub_of_memSizeNorm hn hA, trace_weightedLaplacian_sq]
  exact ⟨hA, (minVariance_eq_quadForm_of_isMinOn hn hw_mem hw_min).trans hvar.symm,
    minVariance_doubleStar_of_isMinOn hw_mem hw_min⟩

/-- Connection to `minVariance` (`IEPL.tex:1319`, case `9 ≤ pq`): when `9 ≤ p * q`, the minimum
variance of `SimpleGraph.doubleStar p q` equals the boundary value corresponding to
`doubleStarNonBridgeWeight p q`. -/
theorem minVariance_doubleStar_of_ge (p q : ℕ) (hpq : 9 ≤ p * q) :
    minVariance (SimpleGraph.doubleStar p q) =
      (doubleStarNonBridgeWeight p q ⬝ᵥ
        (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ doubleStarNonBridgeWeight p q)) /
        ((p + q + 1 : ℕ) : ℝ) - (2 : ℝ) ^ 2 := by
  obtain ⟨_, hw_mem, hw_min⟩ := doubleStarNonBridgeWeight_isMinOn p q hpq
  exact minVariance_doubleStar_of_isMinOn hw_mem hw_min

/-- Unified Double Star minimum variance formula (`IEPL.tex:1319`): `minVariance (doubleStar p q)`
is determined by `doubleStarFullWeight p q` when `p * q < 9` and by `doubleStarNonBridgeWeight p q`
otherwise. -/
theorem minVariance_doubleStar (p q : ℕ) :
    minVariance (SimpleGraph.doubleStar p q) =
      ((if p * q < 9 then doubleStarFullWeight p q else doubleStarNonBridgeWeight p q) ⬝ᵥ
        (lineGraphM2 (SimpleGraph.doubleStar p q) *ᵥ
          (if p * q < 9 then doubleStarFullWeight p q else doubleStarNonBridgeWeight p q))) /
        ((p + q + 1 : ℕ) : ℝ) - (2 : ℝ) ^ 2 := by
  by_cases hpq : p * q < 9
  · simp only [hpq, ↓reduceIte]; exact (minVariance_doubleStar_of_lt p q hpq).2.2
  · simp only [hpq, ↓reduceIte]; exact minVariance_doubleStar_of_ge p q (Nat.le_of_not_lt hpq)

end DoubleStarExample

/-! ### Directional formulas (`obs:qformmin`), Algorithm `alg:gd`, and Convergence Theorem -/

section GradientDescent

variable {V : Type*} [Fintype V]

private lemma continuous_sum_real' {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_inf'_real {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ s.inf' hs (fun a ↦ f a x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    simp_rw [Finset.inf'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).min (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_sup'_real {X α : Type*} [TopologicalSpace X] {s : Finset α}
    (hs : s.Nonempty) {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ s.sup' hs (fun a ↦ f a x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- `obs:qformmin` (linear term for `d = e_i - e_j`):
`-(wᵀ M₂ (e_i - e_j)) = (M₂ w)_j - (M₂ w)_i`. -/
theorem lineGraphM2_dir_linear [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (i j : G.edgeSet) :
    -(w ⬝ᵥ (lineGraphM2 G *ᵥ
      ((Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ)))) =
      (lineGraphM2 G *ᵥ w) j - (lineGraphM2 G *ᵥ w) i := by
  have hcomm : w ⬝ᵥ (lineGraphM2 G *ᵥ
      ((Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ))) =
      ((Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ (lineGraphM2 G *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_lineGraphM2 G).eq,
      dotProduct_comm]
  rw [hcomm]; simp [sub_dotProduct]

/-- `obs:qformmin` (quadratic term for `d = e_i - e_j`, `i ≠ j`):
`dᵀ M₂ d = 6` if `i` and `j` are incident in `G` (`G.lineGraph.Adj i j`), and `8` otherwise. -/
theorem lineGraphM2_dir_quad [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel G.lineGraph.Adj] {i j : G.edgeSet} (hij : i ≠ j) :
    ((Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ)) ⬝ᵥ
      (lineGraphM2 G *ᵥ ((Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ))) =
        if G.lineGraph.Adj i j then 6 else 8 := by
  set d : G.edgeSet → ℝ := (Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ)
  have hmul : ∀ e : G.edgeSet, (lineGraphM2 G *ᵥ d) e = lineGraphM2 G e i - lineGraphM2 G e j :=
    fun e ↦ by simp [d, mulVec, dotProduct_sub]
  have hdot : d ⬝ᵥ (lineGraphM2 G *ᵥ d) =
      lineGraphM2 G i i - lineGraphM2 G i j - (lineGraphM2 G j i - lineGraphM2 G j j) := by
    simp [d, sub_dotProduct, hmul]
  rw [hdot, lineGraphM2_apply_diag G i, lineGraphM2_apply_diag G j,
    (isSymm_lineGraphM2 G).apply i j]
  by_cases hadj : G.lineGraph.Adj i j
  · simp only [hadj, ↓reduceIte, lineGraphM2_apply_of_adj G hadj]; norm_num
  · simp only [hadj, ↓reduceIte, lineGraphM2_apply_of_not_adj G hij hadj]; norm_num

/-- If `G.edgeFinset` is nonempty, then `Finset.univ : Finset G.edgeSet` is nonempty. -/
theorem univ_edgeSet_nonempty_of_edgeFinset_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) : (Finset.univ : Finset G.edgeSet).Nonempty := by
  obtain ⟨e, he⟩ := hE; exact ⟨⟨e, G.mem_edgeFinset.mp he⟩, Finset.mem_univ _⟩

/-- Minimum entry `min_k (M₂ w)_k` (guarded to `0` when `G` has no edges). -/
noncomputable def gdMinGrad (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) : ℝ :=
  if hE : G.edgeFinset.Nonempty then
    Finset.univ.inf' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
      (fun k ↦ (lineGraphM2 G *ᵥ w) k)
  else 0

/-- Definitional equation for `gdMinGrad`. -/
theorem gdMinGrad_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) :
    gdMinGrad G w = if hE : G.edgeFinset.Nonempty then
      Finset.univ.inf' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
        (fun k ↦ (lineGraphM2 G *ᵥ w) k) else 0 := by rfl

/-- Index `i` achieving `min_k (M₂ w)_k` (Step 2 of Algorithm `alg:gd`). -/
noncomputable def gdMinIdx (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) : G.edgeSet :=
  (Finset.exists_mem_eq_inf' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
    (fun k ↦ (lineGraphM2 G *ᵥ w) k)).choose

/-- Definitional equation for `gdMinIdx`. -/
theorem gdMinIdx_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) :
    gdMinIdx G hE w = (Finset.exists_mem_eq_inf' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
      (fun k ↦ (lineGraphM2 G *ᵥ w) k)).choose := by rfl

/-- `gdMinIdx` achieves `gdMinGrad`. -/
theorem gdMinIdx_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) :
    (lineGraphM2 G *ᵥ w) (gdMinIdx G hE w) = gdMinGrad G w := by
  simp only [gdMinGrad, hE, ↓reduceDIte, gdMinIdx]
  exact ((Finset.exists_mem_eq_inf' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
    (fun k ↦ (lineGraphM2 G *ᵥ w) k)).choose_spec.2).symm

/-- `gdMinGrad G w ≤ (M₂ w) k` for every edge `k`. -/
theorem gdMinGrad_le (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) (k : G.edgeSet) :
    gdMinGrad G w ≤ (lineGraphM2 G *ᵥ w) k := by
  have hE : G.edgeFinset.Nonempty := ⟨k.1, G.mem_edgeFinset.mpr k.2⟩
  simp only [gdMinGrad, hE, ↓reduceDIte]; exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Step size candidate `η_j(w) = min (((M₂ w)_j - min_k (M₂ w)_k) / 8) (w j)`. -/
noncomputable def gdEtaCoord (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (j : G.edgeSet) : ℝ :=
  min (((lineGraphM2 G *ᵥ w) j - gdMinGrad G w) / 8) (w j)

/-- Definitional equation for `gdEtaCoord`. -/
theorem gdEtaCoord_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (j : G.edgeSet) :
    gdEtaCoord G w j = min (((lineGraphM2 G *ᵥ w) j - gdMinGrad G w) / 8) (w j) := by rfl

/-- Merit function `η(w) = max_j η_j(w)` (guarded to `0` when `G` has no edges). -/
noncomputable def gdEta (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) : ℝ :=
  if hE : G.edgeFinset.Nonempty then
    Finset.univ.sup' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE) (gdEtaCoord G w)
  else 0

/-- Definitional equation for `gdEta`. -/
theorem gdEta_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : G.edgeSet → ℝ) :
    gdEta G w = if hE : G.edgeFinset.Nonempty then
      Finset.univ.sup' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE) (gdEtaCoord G w)
    else 0 := by rfl

/-- Index `j` maximizing `gdEtaCoord G w` (Step 4 of Algorithm `alg:gd`). -/
noncomputable def gdMaxIdx (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) : G.edgeSet :=
  (Finset.exists_mem_eq_sup' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
    (gdEtaCoord G w)).choose

/-- Definitional equation for `gdMaxIdx`. -/
theorem gdMaxIdx_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) :
    gdMaxIdx G hE w = (Finset.exists_mem_eq_sup' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
      (gdEtaCoord G w)).choose := by rfl

/-- `gdMaxIdx` achieves `gdEta`. -/
theorem gdMaxIdx_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) :
    gdEtaCoord G w (gdMaxIdx G hE w) = gdEta G w := by
  simp only [gdEta, hE, ↓reduceDIte, gdMaxIdx]
  exact ((Finset.exists_mem_eq_sup' (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE)
    (gdEtaCoord G w)).choose_spec.2).symm

/-- `gdEtaCoord G w j ≤ gdEta G w` for every edge `j`. -/
theorem gdEtaCoord_le_gdEta (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) (j : G.edgeSet) : gdEtaCoord G w j ≤ gdEta G w := by
  have hE : G.edgeFinset.Nonempty := ⟨j.1, G.mem_edgeFinset.mpr j.2⟩
  simp only [gdEta, hE, ↓reduceDIte]; exact Finset.le_sup' (gdEtaCoord G w) (Finset.mem_univ j)

/-- `0 ≤ gdEta G w` for any `w ∈ feasibleRegion G`. -/
theorem gdEta_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : w ∈ feasibleRegion G) : 0 ≤ gdEta G w := by
  by_cases hE : G.edgeFinset.Nonempty
  · let i := gdMinIdx G hE w
    have hi : 0 ≤ gdEtaCoord G w i := by
      rw [gdEtaCoord_def]; refine le_min ?_ (((mem_feasibleRegion_iff G).mp hw).2 i)
      rw [gdMinIdx_spec G hE w, sub_self, zero_div]
    exact hi.trans (gdEtaCoord_le_gdEta G w i)
  · simp [gdEta, hE]

/-- Continuity of `gdEta G`. -/
theorem continuous_gdEta (G : SimpleGraph V) [DecidableRel G.Adj] : Continuous (gdEta G) := by
  by_cases hE : G.edgeFinset.Nonempty
  · have hM : ∀ k : G.edgeSet, Continuous fun w : G.edgeSet → ℝ ↦ (lineGraphM2 G *ᵥ w) k :=
      fun k ↦ by
        have : (fun w : G.edgeSet → ℝ ↦ (lineGraphM2 G *ᵥ w) k) =
            fun w ↦ ∑ e : G.edgeSet, lineGraphM2 G k e * w e := by ext w; simp [mulVec, dotProduct]
        rw [this]
        exact continuous_sum_real' Finset.univ fun e _ ↦ continuous_const.mul (continuous_apply e)
    have hmin : Continuous (gdMinGrad G) := by
      have : gdMinGrad G = fun w ↦ Finset.univ.inf'
          (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE) (fun k ↦ (lineGraphM2 G *ᵥ w) k) := by
        ext w; simp [gdMinGrad, hE]
      rw [this]; exact continuous_inf'_real _ fun k _ ↦ hM k
    have heta : gdEta G = fun w ↦ Finset.univ.sup'
        (univ_edgeSet_nonempty_of_edgeFinset_nonempty hE) (gdEtaCoord G w) := by
      ext w; simp [gdEta, hE]
    rw [heta]
    exact continuous_sup'_real _ fun j _ ↦ (((hM j).sub hmin).div_const 8).min (continuous_apply j)
  · have : gdEta G = fun _ ↦ 0 := by ext w; simp [gdEta, hE]
    rw [this]; exact continuous_const

/-- `gdEta G w = 0` iff `w` is a global minimizer on `feasibleRegion G` (`IEPL.tex:1364`). -/
theorem gdEta_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : w ∈ feasibleRegion G) :
    gdEta G w = 0 ↔
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w := by
  rw [isMinOn_iff_isLocalMinOn_of_posDef (posDef_lineGraphM2 G) (convex_feasibleRegion G) hw,
    isLocalMinOn_feasibleRegion_iff_kkt G hw]
  constructor
  · intro h0 i j hwj
    have hle : gdEtaCoord G w j ≤ 0 := h0 ▸ gdEtaCoord_le_gdEta G w j
    have hmin_le : ((lineGraphM2 G *ᵥ w) j - gdMinGrad G w) / 8 ≤ 0 := by
      rcases le_total (((lineGraphM2 G *ᵥ w) j - gdMinGrad G w) / 8) (w j) with h | h
      · rwa [gdEtaCoord, min_eq_left h] at hle
      · rw [gdEtaCoord, min_eq_right h] at hle; linarith
    exact (by linarith : (lineGraphM2 G *ᵥ w) j ≤ gdMinGrad G w).trans (gdMinGrad_le G w i)
  · intro hkkt
    by_cases hE : G.edgeFinset.Nonempty
    · refine le_antisymm ?_ (gdEta_nonneg G hw)
      simp only [gdEta, hE, ↓reduceDIte]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
      by_cases hwj : 0 < w j
      · have hle : (lineGraphM2 G *ᵥ w) j ≤ gdMinGrad G w := by
          rw [← gdMinIdx_spec G hE w]; exact hkkt (gdMinIdx G hE w) j hwj
        exact (min_le_left _ _).trans (by linarith)
      · have hwj0 : w j = 0 :=
          le_antisymm (not_lt.mp hwj) (((mem_feasibleRegion_iff G).mp hw).2 j)
        exact (min_le_right _ _).trans hwj0.le
    · simp [gdEta, hE]

/-- One iteration of Algorithm `alg:gd` (`IEPL.tex:1343-1346`). -/
noncomputable def gdStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : G.edgeSet → ℝ) : G.edgeSet → ℝ := fun e ↦
  if hE : G.edgeFinset.Nonempty then
    w e + gdEta G w *
      ((@ite ℝ (e = gdMinIdx G hE w) (Classical.propDecidable _) 1 0) -
        (@ite ℝ (e = gdMaxIdx G hE w) (Classical.propDecidable _) 1 0))
  else w e

/-- Definitional equation for `gdStep` when `G.edgeFinset.Nonempty`. -/
theorem gdStep_of_nonempty [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : G.edgeFinset.Nonempty) (w : G.edgeSet → ℝ) :
    gdStep G w = w + gdEta G w •
      ((Pi.single (gdMinIdx G hE w) (1 : ℝ) : G.edgeSet → ℝ) -
        Pi.single (gdMaxIdx G hE w) (1 : ℝ)) := by
  ext e
  simp only [gdStep, hE, ↓reduceDIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    Pi.single_apply]
  have h1 : @ite ℝ (e = gdMinIdx G hE w) (Classical.propDecidable _) 1 0 =
      if e = gdMinIdx G hE w then 1 else 0 := by by_cases h : e = gdMinIdx G hE w <;> simp [h]
  have h2 : @ite ℝ (e = gdMaxIdx G hE w) (Classical.propDecidable _) 1 0 =
      if e = gdMaxIdx G hE w then 1 else 0 := by by_cases h : e = gdMaxIdx G hE w <;> simp [h]
  rw [h1, h2]

/-- The sequence `w_n` generated by Algorithm `alg:gd` starting at `w_0 = 1` (`IEPL.tex:1342`). -/
noncomputable def gdSeq (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → (G.edgeSet → ℝ)
  | 0 => 1
  | n + 1 => gdStep G (gdSeq G n)

@[simp] theorem gdSeq_zero (G : SimpleGraph V) [DecidableRel G.Adj] : gdSeq G 0 = 1 := by rfl

@[simp] theorem gdSeq_succ (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    gdSeq G (n + 1) = gdStep G (gdSeq G n) := by rfl

/-- `gdStep` preserves `feasibleRegion G`. -/
theorem gdStep_mem_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : w ∈ feasibleRegion G) : gdStep G w ∈ feasibleRegion G := by
  classical
  by_cases hE : G.edgeFinset.Nonempty
  · rw [gdStep_of_nonempty G hE w]
    set i := gdMinIdx G hE w; set j := gdMaxIdx G hE w; set η := gdEta G w
    set d : G.edgeSet → ℝ := (Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ)
    have hη_nn : 0 ≤ η := gdEta_nonneg G hw
    have hη_le_wj : η ≤ w j := by
      have hspec := gdMaxIdx_spec G hE w; change gdEtaCoord G w j = η at hspec
      rw [← hspec, gdEtaCoord_def]; exact min_le_right _ _
    rw [mem_feasibleRegion_iff] at hw ⊢; refine ⟨?_, fun e ↦ ?_⟩
    · have hdsum : ∑ e : G.edgeSet, d e = 0 := by simp [d]
      change ∑ e : G.edgeSet, (w e + η * d e) = (G.edgeFinset.card : ℝ)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw.1, hdsum, mul_zero, add_zero]
    · change 0 ≤ w e + η * ((Pi.single i (1 : ℝ) : G.edgeSet → ℝ) e -
        (Pi.single j (1 : ℝ) : G.edgeSet → ℝ) e)
      simp only [Pi.single_apply]
      by_cases hei : e = i <;> by_cases hej : e = j
      · rw [ite_eq_left hei, ite_eq_left hej]; linarith [hw.2 e]
      · rw [ite_eq_left hei, ite_eq_right hej]; linarith [hw.2 e]
      · rw [ite_eq_right hei, ite_eq_left hej, hej]; linarith
      · rw [ite_eq_right hei, ite_eq_right hej]; linarith [hw.2 e]
  · have hstep : gdStep G w = w := by ext e; simp [gdStep, hE]
    rwa [hstep]

/-- Every iterate `gdSeq G n` lies in `feasibleRegion G`. -/
theorem gdSeq_mem_feasibleRegion (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    gdSeq G n ∈ feasibleRegion G := by
  induction n with
  | zero => exact one_mem_feasibleRegion G
  | succ _ ih => exact gdStep_mem_feasibleRegion G ih

/-- Sufficient decrease per step (`IEPL.tex:1365-1368`):
`6 * (gdEta G w)^2 ≤ wᵀ M₂ w - (gdStep G w)ᵀ M₂ (gdStep G w)`. -/
theorem gdStep_decrease (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : G.edgeSet → ℝ} (hw : w ∈ feasibleRegion G) :
    6 * (gdEta G w) ^ 2 ≤
      w ⬝ᵥ (lineGraphM2 G *ᵥ w) - gdStep G w ⬝ᵥ (lineGraphM2 G *ᵥ gdStep G w) := by
  classical
  by_cases hE : G.edgeFinset.Nonempty
  · rw [gdStep_of_nonempty G hE w]
    set i := gdMinIdx G hE w; set j := gdMaxIdx G hE w; set η := gdEta G w
    set d : G.edgeSet → ℝ := (Pi.single i (1 : ℝ) : G.edgeSet → ℝ) - Pi.single j (1 : ℝ)
    have hη_nn : 0 ≤ η := gdEta_nonneg G hw
    have hη_le_t : η ≤ ((lineGraphM2 G *ᵥ w) j - (lineGraphM2 G *ᵥ w) i) / 8 := by
      have hmax := gdMaxIdx_spec G hE w; have hmin := gdMinIdx_spec G hE w
      change gdEtaCoord G w j = η at hmax; change (lineGraphM2 G *ᵥ w) i = gdMinGrad G w at hmin
      rw [← hmax, gdEtaCoord_def, ← hmin]; exact min_le_left _ _
    have hlin := lineGraphM2_dir_linear G w i j
    have hexp := quadForm_add_smul (isSymm_lineGraphM2 G) w d η
    by_cases hij : i = j
    · have hη0 : η = 0 := by rw [hij, sub_self, zero_div] at hη_le_t; linarith
      change 6 * η ^ 2 ≤ w ⬝ᵥ (lineGraphM2 G *ᵥ w) - (w + η • d) ⬝ᵥ (lineGraphM2 G *ᵥ (w + η • d))
      rw [hexp, hη0]; simp
    · have hq_le8 : d ⬝ᵥ (lineGraphM2 G *ᵥ d) ≤ 8 := by
        rw [lineGraphM2_dir_quad G hij]; split_ifs <;> norm_num
      have hlin_bound : 8 * η ≤ -(w ⬝ᵥ (lineGraphM2 G *ᵥ d)) := by linarith
      change 6 * η ^ 2 ≤ w ⬝ᵥ (lineGraphM2 G *ᵥ w) - (w + η • d) ⬝ᵥ (lineGraphM2 G *ᵥ (w + η • d))
      have hdrop : w ⬝ᵥ (lineGraphM2 G *ᵥ w) - (w + η • d) ⬝ᵥ (lineGraphM2 G *ᵥ (w + η • d)) =
          2 * (-(w ⬝ᵥ (lineGraphM2 G *ᵥ d))) * η - (d ⬝ᵥ (lineGraphM2 G *ᵥ d)) * η ^ 2 := by
        rw [hexp]; ring
      rw [hdrop]
      have h1 : 16 * η ^ 2 ≤ 2 * (-(w ⬝ᵥ (lineGraphM2 G *ᵥ d))) * η := by nlinarith
      have h2 : (d ⬝ᵥ (lineGraphM2 G *ᵥ d)) * η ^ 2 ≤ 8 * η ^ 2 :=
        mul_le_mul_of_nonneg_right hq_le8 (sq_nonneg η)
      nlinarith
  · have hstep : gdStep G w = w := by ext e; simp [gdStep, hE]
    rw [hstep]; simp [gdEta, hE]

/-- Quadratic growth at the global minimizer `w_min ∈ feasibleRegion G` (`IEPL.tex:1374-1378`):
`2 * ‖w - w_min‖₂² ≤ wᵀ M₂ w - w_minᵀ M₂ w_min`. -/
theorem quadForm_sub_min_ge_two_mul_dotProduct (G : SimpleGraph V) [DecidableRel G.Adj]
    {w_min w : G.edgeSet → ℝ} (hmin_mem : w_min ∈ feasibleRegion G)
    (hmin : IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w_min)
    (hw : w ∈ feasibleRegion G) :
    2 * ((w - w_min) ⬝ᵥ (w - w_min)) ≤
      w ⬝ᵥ (lineGraphM2 G *ᵥ w) - w_min ⬝ᵥ (lineGraphM2 G *ᵥ w_min) := by
  have hsym := isSymm_lineGraphM2 G
  have hlin : 0 ≤ w_min ⬝ᵥ (lineGraphM2 G *ᵥ (w - w_min)) := by
    by_contra hneg; push Not at hneg
    have hq_nn : 0 ≤ (w - w_min) ⬝ᵥ (lineGraphM2 G *ᵥ (w - w_min)) := by
      simpa using (posDef_lineGraphM2 G).posSemidef.dotProduct_mulVec_nonneg (w - w_min)
    let a := (w - w_min) ⬝ᵥ (lineGraphM2 G *ᵥ (w - w_min))
    let b := w_min ⬝ᵥ (lineGraphM2 G *ᵥ (w - w_min))
    let t : ℝ := min (1 : ℝ) (-b / (a + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have h1 : (a + 1) * t ≤ -b := (le_div_iff₀' (by linarith : 0 < a + 1)).mp (min_le_right _ _)
    have hmem : w_min + t • (w - w_min) ∈ feasibleRegion G := by
      have heq : w_min + t • (w - w_min) = (1 - t) • w_min + t • w := by ext e; simp; ring
      rw [heq]; exact (convex_feasibleRegion G) hmin_mem hw (by linarith) ht_pos.le (by ring)
    have hle : w_min ⬝ᵥ (lineGraphM2 G *ᵥ w_min) ≤
        (w_min + t • (w - w_min)) ⬝ᵥ (lineGraphM2 G *ᵥ (w_min + t • (w - w_min))) := hmin hmem
    have hexp := quadForm_add_smul hsym w_min (w - w_min) t
    have h2 : 2 * b + a * t < 0 := by nlinarith
    have h3 : 2 * b * t + a * t ^ 2 < 0 := by nlinarith
    linarith
  have hw_eq : w = w_min + (1 : ℝ) • (w - w_min) := by ext e; simp
  have hexp := quadForm_add_smul hsym w_min (w - w_min) 1
  rw [← hw_eq] at hexp; linarith [two_mul_dotProduct_le_lineGraphM2 G (w - w_min)]

/-- Convergence Theorem (`IEPL.tex:1352-1379`): the gradient descent sequence `gdSeq G`
converges to the unique global minimizer `w_min` of `w ↦ wᵀ M₂ w` on `feasibleRegion G`. -/
theorem gdSeq_tendsto_min (G : SimpleGraph V) [DecidableRel G.Adj]
    {w_min : G.edgeSet → ℝ} (hmin_mem : w_min ∈ feasibleRegion G)
    (hmin : IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w_min) :
    Tendsto (gdSeq G) atTop (𝓝 w_min) := by
  let f : (G.edgeSet → ℝ) → ℝ := fun w ↦ w ⬝ᵥ (lineGraphM2 G *ᵥ w)
  have hf_cont : Continuous f := continuous_quadForm (lineGraphM2 G)
  have hmem : ∀ n, gdSeq G n ∈ feasibleRegion G := gdSeq_mem_feasibleRegion G
  have hdec : ∀ n, 6 * (gdEta G (gdSeq G n)) ^ 2 ≤
      f (gdSeq G n) - f (gdSeq G (n + 1)) := fun n ↦ gdStep_decrease G (hmem n)
  have hanti : Antitone (fun n ↦ f (gdSeq G n)) := antitone_nat_of_succ_le fun n ↦ by
    have : 0 ≤ 6 * (gdEta G (gdSeq G n)) ^ 2 := by positivity
    linarith [hdec n]
  have hbdd : BddBelow (Set.range (fun n ↦ f (gdSeq G n))) :=
    ⟨f w_min, by rintro _ ⟨n, rfl⟩; exact hmin (hmem n)⟩
  set L := ⨅ n, f (gdSeq G n)
  have hf_lim : Tendsto (fun n ↦ f (gdSeq G n)) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hdiff_lim : Tendsto (fun n ↦ f (gdSeq G n) - f (gdSeq G (n + 1))) atTop (𝓝 0) := by
    simpa [sub_self] using hf_lim.sub (hf_lim.comp (tendsto_add_atTop_nat 1))
  have hη_lim : Tendsto (fun n ↦ gdEta G (gdSeq G n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hdiff_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hdiff_lim (6 * ε ^ 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn; rw [Real.dist_eq, sub_zero] at h1 ⊢
    have hη_nn : 0 ≤ gdEta G (gdSeq G n) := gdEta_nonneg G (hmem n)
    have hd_nn : 0 ≤ f (gdSeq G n) - f (gdSeq G (n + 1)) := by
      have : 0 ≤ 6 * (gdEta G (gdSeq G n)) ^ 2 := by positivity
      linarith [hdec n]
    rw [abs_of_nonneg hd_nn] at h1; rw [abs_of_nonneg hη_nn]
    have hsq : (gdEta G (gdSeq G n)) ^ 2 < ε ^ 2 := by linarith [hdec n]
    nlinarith
  obtain ⟨w_inf, hw_inf_mem, φ, hφ_mono, hw_sub⟩ := (isCompact_feasibleRegion G).isSeqCompact hmem
  have hη_inf0 : gdEta G w_inf = 0 := tendsto_nhds_unique
    (((continuous_gdEta G).tendsto w_inf).comp hw_sub) (hη_lim.comp hφ_mono.tendsto_atTop)
  have hw_inf_min : IsMinOn f (feasibleRegion G) w_inf :=
    (gdEta_eq_zero_iff G hw_inf_mem).mp hη_inf0
  have hw_inf_eq : w_inf = w_min :=
    ((strictConvexOn_quadForm_of_posDef (posDef_lineGraphM2 G)).subset
      (Set.subset_univ _) (convex_feasibleRegion G)).eq_of_isMinOn
      hw_inf_min hmin hw_inf_mem hmin_mem
  have hL_eq : L = f w_min := tendsto_nhds_unique (hf_lim.comp hφ_mono.tendsto_atTop)
    (hw_inf_eq ▸ ((hf_cont.tendsto w_inf).comp hw_sub))
  rw [tendsto_pi_nhds]; intro e; rw [Metric.tendsto_atTop] at hf_lim ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hf_lim (2 * ε ^ 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hfn := hN n hn
  rw [hL_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmin (hmem n)))] at hfn
  have hq := quadForm_sub_min_ge_two_mul_dotProduct G hmin_mem hmin (hmem n)
  have he_sq : (gdSeq G n e - w_min e) ^ 2 ≤ (gdSeq G n - w_min) ⬝ᵥ (gdSeq G n - w_min) := by
    have hterm : (gdSeq G n e - w_min e) ^ 2 =
        (gdSeq G n - w_min) e * (gdSeq G n - w_min) e := by simp [sq]
    rw [hterm]
    exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg ((gdSeq G n - w_min) k))
      (Finset.mem_univ e)
  rw [Real.dist_eq]
  have hsq_lt : (gdSeq G n e - w_min e) ^ 2 < ε ^ 2 := by linarith
  nlinarith [abs_nonneg (gdSeq G n e - w_min e), sq_abs (gdSeq G n e - w_min e)]

/-- Convergence Theorem (`IEPL.tex:1352-1354`, existential form): there is a unique global
minimizer `w_min` of `w ↦ wᵀ M₂ w` on `feasibleRegion G`, and `gdSeq G` converges to
`w_min`. -/
theorem existsUnique_isMinOn_and_gdSeq_tendsto (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃! w_min, w_min ∈ feasibleRegion G ∧
      IsMinOn (fun x ↦ x ⬝ᵥ (lineGraphM2 G *ᵥ x)) (feasibleRegion G) w_min ∧
      Tendsto (gdSeq G) atTop (𝓝 w_min) := by
  obtain ⟨w_min, ⟨hw_mem, hw_min⟩, huniq⟩ := existsUnique_isMinOn_feasibleRegion G
  exact ⟨w_min, ⟨hw_mem, hw_min, gdSeq_tendsto_min G hw_mem hw_min⟩,
    fun w ⟨hwm, hwn, _⟩ ↦ huniq w ⟨hwm, hwn⟩⟩

end GradientDescent

end Papers.arxiv_2411_00292
