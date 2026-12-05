module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14307.GraphBalls

import Mathlib.Data.ZMod.Basic

/-!
# Existence and Class Permutation Symmetry of Random `k`-Regular Graphs

Constructs explicit simple $\mathbf{k}$-regular graphs for large admissible $N$ and establishes
class-preserving permutation invariance, identical class-wise magnetization and two-point
correlation distributions, and exact edge-sum correlation identities under `randomKRegularMeasure`
and `randomKRegularEdgeMeasure`.

## Main declarations
- Existence: `edgeIdx_vertex_ne`, `nonempty_kRegularGraphs_of_bounds`, `eventually_lt_classCard`,
  `eventually_nonempty_kRegularGraphs`, `eventually_isProbabilityMeasure_randomKRegularMeasure`,
  `nonempty_kRegularGraphsWithEdge_of_nonempty`, `isProbabilityMeasure_randomKRegularEdgeMeasure`,
  `eventually_nonempty_kRegularGraphsWithEdge`,
  `eventually_isProbabilityMeasure_randomKRegularEdgeMeasure`.
- Symmetry & edge sums: `card_adj_pairs_eq`, `mem_kRegularGraphs_map_iff`,
  `randomKRegularMeasure_preimage_map`, `integral_randomKRegularMeasure_map`,
  `sum_graphMagnetization_const_class`, `same_dist_graphMagnetization`,
  `eLpNorm_graphMagnetization_eq`, `classEdges`, `classEdges_symm`, `card_classEdges_mul`,
  `card_classEdges`, `card_classEdges_cast_real`, `edgeTwoPointCorr`,
  `randomKRegularEdgeMeasure_preimage_map`, `integral_randomKRegularEdgeMeasure_map`,
  `same_dist_graphTwoPointCorr`, `eLpNorm_graphTwoPointCorr_edge_eq`,
  `same_dist_graphTwoPointCorr_randomKRegularMeasure`, `eLpNorm_graphTwoPointCorr_eq`,
  `sum_graphTwoPointCorr_edge_identity`.

## Source correspondence
In `Draft2.tex` (`arXiv:2403.14307v1`):
- Section 2 (`Draft2.tex:119-143`): existence of simple $\mathbf{k}$-regular
  graphs for large admissible $N$.
- Section 2 (`Draft2.tex:197-209`): identical class-wise
  distributions of magnetizations and two-point correlations under $\mathbb{P}$, and exact
  edge-sum correlation identity.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Explicit Existence of Simple `k`-Regular Graphs -/

section Existence

private lemma natCast_val_lt {M j : ℕ} (hj : j < M) : ((j : ZMod M).val) = j := by
  have : NeZero M := ⟨by omega⟩; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]

private lemma exists_circulant_rel {M d : ℕ} (hd : d < M) (heven : Even (M * d)) :
    ∃ R : Fin M → Fin M → Prop, (∀ x, ¬ R x x) ∧ (∀ x y, R x y → R y x) ∧
      ∀ x, ∀ [DecidablePred (R x)], (Finset.univ.filter (R x)).card = d := by
  have : NeZero M := ⟨by omega⟩
  have hMeven : Odd d → Even M := fun ho ↦
    (Nat.even_mul.mp heven).resolve_right (Nat.not_even_iff_odd.mpr ho)
  let I₁ := Finset.Icc 1 (d / 2); let I₂ := Finset.Icc (M - d / 2) (M - 1)
  let I₃ : Finset ℕ := if Odd d then {M / 2} else ∅
  let I := I₁ ∪ I₂ ∪ I₃
  have hI_mem : ∀ {j}, j ∈ I → 0 < j ∧ j < M ∧ M - j ∈ I := fun {j} hj ↦ by
    simp only [I, I₁, I₂, I₃, Finset.mem_union, Finset.mem_Icc] at hj ⊢
    rcases hj with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
    · exact ⟨by omega, by omega, Or.inl (Or.inr ⟨by omega, by omega⟩)⟩
    · exact ⟨by omega, by omega, Or.inl (Or.inl ⟨by omega, by omega⟩)⟩
    · split_ifs at h3 ⊢ with hodd
      · rw [Finset.mem_singleton] at h3 ⊢; rcases hMeven hodd with ⟨q, hq⟩
        exact ⟨by omega, by omega, Or.inr (by omega)⟩
      · exact absurd h3 (Finset.notMem_empty _)
  have hI12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [I₁, I₂, Finset.mem_Icc] at h1 h2; omega
  have hI123 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_right.mpr fun j h3 h12 ↦ by
    dsimp only [I₃] at h3; split_ifs at h3 with hodd
    · rw [Finset.mem_singleton] at h3; rcases hMeven hodd with ⟨q, hq⟩
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_Icc] at h12; omega
    · exact absurd h3 (Finset.notMem_empty _)
  have hIcard : I.card = d := by
    rw [show I = I₁ ∪ I₂ ∪ I₃ from rfl, Finset.card_union_of_disjoint hI123,
      Finset.card_union_of_disjoint hI12]
    simp only [I₁, I₂, I₃, Nat.card_Icc]
    split_ifs with hodd
    · rw [Finset.card_singleton]; rcases hodd with ⟨m, rfl⟩; omega
    · rw [Finset.card_empty]; rcases Nat.not_odd_iff_even.mp hodd with ⟨m, rfl⟩; omega
  refine ⟨fun x y ↦ ((y.1 : ZMod M) - (x.1 : ZMod M)).val ∈ I,
    fun x h ↦ by simpa using (hI_mem h).1, fun x y h ↦ ?_, fun x _ ↦ ?_⟩
  · set z : ZMod M := (y.1 : ZMod M) - (x.1 : ZMod M)
    have hlt : z.val < M := ZMod.val_lt z
    have hpos : 0 < z.val := (hI_mem h).1
    have hneg : ((x.1 : ZMod M) - (y.1 : ZMod M)) = ((M - z.val : ℕ) : ZMod M) := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_sub]
    rw [hneg, natCast_val_lt (by omega)]; exact (hI_mem h).2.2
  · exact (Finset.card_bij (fun y _ ↦ ((y.1 : ZMod M) - (x.1 : ZMod M)).val)
      (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ heq ↦ by
        have hv := congrArg ZMod.val (sub_left_inj.mp (ZMod.val_injective M heq))
        rw [natCast_val_lt y₁.2, natCast_val_lt y₂.2] at hv; exact Fin.ext hv)
      (fun j hj ↦ ⟨⟨((x.1 : ZMod M) + (j : ZMod M)).val, ZMod.val_lt _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [natCast_val_lt (hI_mem hj).2.1] using hj⟩,
        by simp [natCast_val_lt (hI_mem hj).2.1]⟩)).trans hIcard

private lemma exists_bipartite_rel {N_a N_b d_a d_b : ℕ} (hNb : 0 < N_b) (hda : d_a ≤ N_b)
    (hbal : N_a * d_a = N_b * d_b) :
    ∃ R : Fin N_a → Fin N_b → Prop,
      (∀ x, ∀ [DecidablePred (R x)], (Finset.univ.filter (R x)).card = d_a) ∧
      (∀ y, ∀ [DecidablePred fun x ↦ R x y], (Finset.univ.filter fun x ↦ R x y).card = d_b) := by
  let R : Fin N_a → Fin N_b → Prop := fun x y ↦ ∃ r : Fin d_a, (x.1 * d_a + r.1) % N_b = y.1
  refine ⟨R, fun x _ ↦ ?_, fun y _ ↦ ?_⟩
  · let f : Fin d_a → Fin N_b := fun r ↦ ⟨(x.1 * d_a + r.1) % N_b, Nat.mod_lt _ hNb⟩
    have hfinj : Function.Injective f := fun r₁ r₂ h ↦ by
      have hr : r₁.1 % N_b = r₂.1 % N_b :=
        Nat.ModEq.add_left_cancel' (x.1 * d_a) (congrArg Fin.val h)
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le r₁.2 hda),
        Nat.mod_eq_of_lt (lt_of_lt_of_le r₂.2 hda)] at hr
      exact Fin.ext hr
    rw [show Finset.univ.filter (R x) = Finset.univ.image f by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, R, f]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, Fin.ext hr⟩, fun ⟨r, hr⟩ ↦ ⟨r, congrArg Fin.val hr⟩⟩,
      Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  · by_cases hda0 : d_a = 0
    · subst hda0; have hdb0 : d_b = 0 := by nlinarith
      subst hdb0; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ ⟨r, _⟩ ↦ Fin.elim0 r
    · have hdapos : 0 < d_a := Nat.pos_of_ne_zero hda0
      let g : Fin d_b → Fin N_a := fun q ↦ ⟨(q.1 * N_b + y.1) / d_a, Nat.div_lt_of_lt_mul <| by
        have h1 : q.1 * N_b + y.1 < (q.1 + 1) * N_b := by nlinarith [y.2]
        have h2 : (q.1 + 1) * N_b ≤ d_b * N_b := Nat.mul_le_mul_right N_b q.2
        linarith⟩
      have hginj : Function.Injective g := by
        have hlt_ne : ∀ q₁ q₂ : Fin d_b, q₁.1 < q₂.1 → g q₁ ≠ g q₂ := fun q₁ q₂ h1 h ↦ by
          have hmul : d_a * ((q₁.1 * N_b + y.1) / d_a) = d_a * ((q₂.1 * N_b + y.1) / d_a) :=
            congrArg (d_a * ·) (congrArg Fin.val h)
          have := Nat.div_add_mod (q₁.1 * N_b + y.1) d_a
          have := Nat.div_add_mod (q₂.1 * N_b + y.1) d_a
          have : (q₂.1 * N_b + y.1) % d_a < N_b := lt_of_lt_of_le (Nat.mod_lt _ hdapos) hda
          have h2 : (q₁.1 + 1) * N_b ≤ q₂.1 * N_b := Nat.mul_le_mul_right N_b h1
          rw [add_mul, one_mul] at h2; omega
        intro q₁ q₂ h; rcases lt_trichotomy q₁.1 q₂.1 with h1 | h1 | h1
        · exact absurd h (hlt_ne q₁ q₂ h1)
        · exact Fin.ext h1
        · exact absurd h.symm (hlt_ne q₂ q₁ h1)
      rw [show (Finset.univ.filter fun x : Fin N_a ↦ R x y) = Finset.univ.image g by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, R]
        refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨q, hqx⟩ ↦ ?_⟩
        · let m := x.1 * d_a + r.1
          have hmlt : m < d_b * N_b := by
            have h1 : (x.1 + 1) * d_a ≤ N_a * d_a := Nat.mul_le_mul_right d_a x.2
            have hm_lt : m < (x.1 + 1) * d_a := by dsimp only [m]; linarith [r.2]
            exact hm_lt.trans_le (h1.trans_eq (hbal.trans (mul_comm _ _)))
          refine ⟨⟨m / N_b, Nat.div_lt_of_lt_mul (by linarith)⟩, Fin.ext ?_⟩
          have hdec : (m / N_b) * N_b + y.1 = m := by
            rw [← hr, mul_comm]; exact Nat.div_add_mod m N_b
          change ((m / N_b) * N_b + y.1) / d_a = x.1
          rw [hdec]; dsimp only [m]
          rw [add_comm (x.1 * d_a) r.1, Nat.add_mul_div_right _ _ hdapos,
            Nat.div_eq_of_lt r.2, zero_add]
        · let m := q.1 * N_b + y.1
          refine ⟨⟨m % d_a, Nat.mod_lt _ hdapos⟩, ?_⟩
          rw [← congrArg Fin.val hqx, mul_comm (m / d_a) d_a, Nat.div_add_mod m d_a,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt y.2],
        Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]

private lemma swap_preserves_class {n : ℕ} {α : Fin n → ℚ} {N : ℕ}
    {u v : VertexSet α N} (huv : u.1 = v.1) (x : VertexSet α N) :
    (Equiv.swap u v x).1 = x.1 := by
  by_cases h1 : x = u
  · subst h1; simp [huv]
  · by_cases h2 : x = v
    · subst h2; simp [huv]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma card_filter_class_eq {n : ℕ} {α : Fin n → ℚ} {N : ℕ}
    (P : VertexSet α N → Prop) [DecidablePred P] (b : Fin n) :
    (Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ P w).card =
      (Finset.univ.filter fun y : Fin (classCard α N b) ↦ P ⟨b, y⟩).card := by
  have hset : (Finset.univ.filter fun w : VertexSet α N ↦ w.1 = b ∧ P w) =
      (Finset.univ.filter fun y : Fin (classCard α N b) ↦ P ⟨b, y⟩).image fun y ↦ ⟨b, y⟩ := by
    ext ⟨c, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨hcb, hp⟩ ↦ by subst hcb; exact ⟨y, hp, rfl⟩,
      fun ⟨_, hp, heq⟩ ↦ by cases heq; exact ⟨rfl, hp⟩⟩
  rw [hset, Finset.card_image_of_injective _ fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2]

/-- Two vertices indexed by `e : EdgeIdx k` and `idx₁`, `idx₂` (distinct when `e.1.1 = e.1.2`)
are distinct in `VertexSet α N`. -/
theorem edgeIdx_vertex_ne {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}
    {e : EdgeIdx k} {idx₁ idx₂ : ℕ} (hne : e.1.1 = e.1.2 → idx₁ ≠ idx₂)
    (h₁ : idx₁ < classCard α N e.1.1) (h₂ : idx₂ < classCard α N e.1.2) :
    (⟨e.1.1, ⟨idx₁, h₁⟩⟩ : VertexSet α N) ≠ ⟨e.1.2, ⟨idx₂, h₂⟩⟩ := fun h ↦ by
  have hab : e.1.1 = e.1.2 := congrArg Sigma.fst h
  rcases e with ⟨⟨a, b⟩, _⟩; dsimp only at hab h hne; subst hab
  exact hne rfl (congrArg (fun p : VertexSet α N ↦ p.2.1) h)

variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}

/-- Explicit construction of a simple $\mathbf{k}$-regular graph on `VertexSet α N` whenever
detailed balance, diagonal parity, and class-size bounds hold. -/
theorem nonempty_kRegularGraphs_of_bounds {N : ℕ}
    (hbal : ∀ a b, classCard α N a * k a b = classCard α N b * k b a)
    (heven : ∀ a, Even (classCard α N a * k a a))
    (hdiag : ∀ a, k a a < classCard α N a)
    (hoff : ∀ a b, a ≠ b → k a b ≤ classCard α N b) :
    (kRegularGraphs k α N).Nonempty := by
  classical
  have hpos : ∀ a : Fin n, 0 < classCard α N a := fun a ↦ lt_of_le_of_lt (Nat.zero_le _) (hdiag a)
  let diagR := fun a : Fin n ↦ (exists_circulant_rel (hdiag a) (heven a)).choose
  have hdiagR := fun a : Fin n ↦ (exists_circulant_rel (hdiag a) (heven a)).choose_spec
  let bipR := fun (a b : Fin n) (h : a < b) ↦
    (exists_bipartite_rel (hpos b) (hoff a b h.ne) (hbal a b)).choose
  have hbipR := fun (a b : Fin n) (h : a < b) ↦
    (exists_bipartite_rel (hpos b) (hoff a b h.ne) (hbal a b)).choose_spec
  let adjRel : VertexSet α N → VertexSet α N → Prop := fun u v ↦
    if h : u.1 = v.1 then diagR u.1 u.2 (h ▸ v.2)
    else if hlt : u.1 < v.1 then bipR u.1 v.1 hlt u.2 v.2
    else bipR v.1 u.1 (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)) v.2 u.2
  let G : SimpleGraph (VertexSet α N) :=
    { Adj := adjRel
      symm := ⟨fun ⟨a, x⟩ ⟨b, y⟩ h ↦ by
        by_cases heq : a = b
        · subst heq; simp only [adjRel, ↓reduceDIte] at h ⊢; exact (hdiagR a).2.1 x y h
        · simp only [adjRel, heq, Ne.symm heq, ↓reduceDIte] at h ⊢
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · simpa only [hlt, not_lt.mpr hlt.le, ↓reduceDIte] using h
          · simpa only [hgt, not_lt.mpr hgt.le, ↓reduceDIte] using h⟩
      loopless := ⟨fun u h ↦ by
        simp only [adjRel, ↓reduceDIte] at h; exact (hdiagR u.1).1 u.2 h⟩ }
  refine ⟨G, mem_kRegularGraphs.mpr ?_⟩
  rw [isKRegularGraph_iff_card]; rintro ⟨a, x⟩ b
  rw [card_filter_class_eq (G.Adj ⟨a, x⟩) b]
  by_cases hab : a = b
  · subst hab
    simpa only [G, adjRel, ↓reduceDIte] using (hdiagR a).2.2 x
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · simpa only [G, adjRel, hab, hlt, ↓reduceDIte] using (hbipR a b hlt).1 x
    · simpa only [G, adjRel, hab, not_lt.mpr hgt.le, ↓reduceDIte] using (hbipR b a hgt).2 x

/-- Along `admissibleFilter k α`, every class size `classCard α N a` eventually exceeds `M`. -/
theorem eventually_lt_classCard (hfeas : IsFeasibleMultiregular k α) (M : ℕ) :
    ∀ᶠ N in admissibleFilter k α, ∀ a : Fin n, M < classCard α N a := by
  rw [Filter.eventually_all]; intro a; have hα : 0 < α a := hfeas.alpha_pos a
  filter_upwards [eventually_admissibleFilter k α, Filter.Eventually.filter_mono
    (admissibleFilter_le_atTop k α)
    (Filter.eventually_ge_atTop (Nat.ceil ((M + 1 : ℚ) / α a)))] with N hN hNge
  refine Nat.cast_lt (α := ℚ).mp ?_
  rw [hN.classCard_cast hα.le]
  have h1 := mul_le_mul_of_nonneg_left ((Nat.le_ceil _).trans (Nat.cast_le.mpr hNge)) hα.le
  rw [mul_div_cancel₀ _ hα.ne'] at h1; linarith

/-- For every feasible multiregular specification, `kRegularGraphs k α N` is eventually nonempty
along `admissibleFilter k α`. -/
theorem eventually_nonempty_kRegularGraphs (hfeas : IsFeasibleMultiregular k α) :
    ∀ᶠ N in admissibleFilter k α, (kRegularGraphs k α N).Nonempty := by
  let M : ℕ := Finset.univ.sup fun p : Fin n × Fin n ↦ k p.1 p.2
  filter_upwards [eventually_admissibleFilter k α, eventually_lt_classCard hfeas M] with N hN hlt
  have hle : ∀ a b, k a b ≤ M := fun a b ↦
    Finset.le_sup (f := fun p : Fin n × Fin n ↦ k p.1 p.2) (Finset.mem_univ (a, b))
  exact nonempty_kRegularGraphs_of_bounds
    (fun a b ↦ hN.balance (fun c ↦ (hfeas.alpha_pos c).le) hfeas.detailed_balance a b)
    ((isAdmissibleN_def k α N).mp hN).2.2
    (fun a ↦ lt_of_le_of_lt (hle a a) (hlt a)) (fun a b _ ↦ (lt_of_le_of_lt (hle a b) (hlt b)).le)

/-- `randomKRegularMeasure k α N` is eventually a probability measure along `admissibleFilter`. -/
theorem eventually_isProbabilityMeasure_randomKRegularMeasure
    (hfeas : IsFeasibleMultiregular k α) :
    ∀ᶠ N in admissibleFilter k α, IsProbabilityMeasure (randomKRegularMeasure k α N) := by
  filter_upwards [eventually_nonempty_kRegularGraphs hfeas] with N hne
  rw [randomKRegularMeasure_def]; exact isProbabilityMeasure_uniformFinsetMeasure hne

/-- If `kRegularGraphs k α N` is nonempty, then for distinct `u ≠ v` with `k u.1 v.1 ≠ 0`, there
exists a $\mathbf{k}$-regular graph containing the edge `s(u, v)`. -/
theorem nonempty_kRegularGraphsWithEdge_of_nonempty {N : ℕ} {u v : VertexSet α N}
    (hG : (kRegularGraphs k α N).Nonempty) (huv : u ≠ v) (hk : k u.1 v.1 ≠ 0) :
    (kRegularGraphsWithEdge k α N u v).Nonempty := by
  classical
  obtain ⟨G, hGmem⟩ := hG; have hGreg := mem_kRegularGraphs.mp hGmem
  obtain ⟨w, hw⟩ : (Finset.univ.filter fun w : VertexSet α N ↦ w.1 = v.1 ∧ G.Adj u w).Nonempty :=
    Finset.card_pos.mp ((isKRegularGraph_iff_card.mp hGreg u v.1).symm ▸ Nat.pos_of_ne_zero hk)
  obtain ⟨_, hw1, hadj⟩ := Finset.mem_filter.mp hw
  let σ : Equiv.Perm (VertexSet α N) := Equiv.swap w v
  have hσu : σ u = u := Equiv.swap_apply_of_ne_of_ne (G.ne_of_adj hadj) huv
  have hσw : σ w = v := Equiv.swap_apply_left w v
  refine ⟨G.map σ, mem_kRegularGraphsWithEdge.mpr ⟨
    (isKRegularGraph_iff_of_iso (SimpleGraph.Iso.map σ G) (swap_preserves_class hw1)).mp hGreg,
    by rw [← hσu, ← hσw]; exact (SimpleGraph.Iso.map σ G).map_adj_iff.mpr hadj⟩⟩

/-- Pointwise probability-measure property for `randomKRegularEdgeMeasure`. -/
theorem isProbabilityMeasure_randomKRegularEdgeMeasure {N : ℕ} {u v : VertexSet α N}
    (hG : (kRegularGraphs k α N).Nonempty) (huv : u ≠ v) (hk : k u.1 v.1 ≠ 0) :
    IsProbabilityMeasure (randomKRegularEdgeMeasure k α N u v) := by
  rw [randomKRegularEdgeMeasure_def]
  exact isProbabilityMeasure_uniformFinsetMeasure
    (nonempty_kRegularGraphsWithEdge_of_nonempty hG huv hk)

/-- For any `e : EdgeIdx k` and fixed indices `idx₁`, `idx₂` (distinct when `e.1.1 = e.1.2`),
`kRegularGraphsWithEdge` is eventually nonempty along `admissibleFilter k α`. -/
theorem eventually_nonempty_kRegularGraphsWithEdge (hfeas : IsFeasibleMultiregular k α)
    (e : EdgeIdx k) (idx₁ idx₂ : ℕ) (hne : e.1.1 = e.1.2 → idx₁ ≠ idx₂) :
    ∀ᶠ N in admissibleFilter k α,
      ∃ (h₁ : idx₁ < classCard α N e.1.1) (h₂ : idx₂ < classCard α N e.1.2),
        (kRegularGraphsWithEdge k α N ⟨e.1.1, ⟨idx₁, h₁⟩⟩ ⟨e.1.2, ⟨idx₂, h₂⟩⟩).Nonempty := by
  filter_upwards [eventually_nonempty_kRegularGraphs hfeas,
    eventually_lt_classCard hfeas (max idx₁ idx₂)] with N hG hlt
  have h₁ : idx₁ < classCard α N e.1.1 := lt_of_le_of_lt (le_max_left _ _) (hlt e.1.1)
  have h₂ : idx₂ < classCard α N e.1.2 := lt_of_le_of_lt (le_max_right _ _) (hlt e.1.2)
  exact ⟨h₁, h₂, nonempty_kRegularGraphsWithEdge_of_nonempty hG (edgeIdx_vertex_ne hne h₁ h₂) e.2⟩

/-- Along `admissibleFilter k α`, `randomKRegularEdgeMeasure` is eventually a probability measure
for fixed vertex indices `idx₁`, `idx₂` on any directed class edge `e : EdgeIdx k`. -/
theorem eventually_isProbabilityMeasure_randomKRegularEdgeMeasure
    (hfeas : IsFeasibleMultiregular k α) (e : EdgeIdx k) (idx₁ idx₂ : ℕ)
    (hne : e.1.1 = e.1.2 → idx₁ ≠ idx₂) :
    ∀ᶠ N in admissibleFilter k α,
      ∃ (h₁ : idx₁ < classCard α N e.1.1) (h₂ : idx₂ < classCard α N e.1.2),
        IsProbabilityMeasure
          (randomKRegularEdgeMeasure k α N ⟨e.1.1, ⟨idx₁, h₁⟩⟩ ⟨e.1.2, ⟨idx₂, h₂⟩⟩) := by
  filter_upwards [eventually_nonempty_kRegularGraphsWithEdge hfeas e idx₁ idx₂ hne] with N h
  rcases h with ⟨h₁, h₂, hne'⟩; refine ⟨h₁, h₂, ?_⟩
  rw [randomKRegularEdgeMeasure_def]; exact isProbabilityMeasure_uniformFinsetMeasure hne'

end Existence

/-! ### 2. Vertex-Class Permutation Symmetry and Edge-Sum Identities -/

section Symmetry

variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ} {N : ℕ}

private lemma map_perm_symm_map {V : Type*} (σ : Equiv.Perm V) (G : SimpleGraph V) :
    (G.map σ).map σ.symm = G := by
  rw [SimpleGraph.map_map, show (σ.symm : V → V) ∘ σ = id from by ext x; simp, SimpleGraph.map_id]

private lemma map_perm_injective {V : Type*} (σ : Equiv.Perm V) :
    Function.Injective (fun G : SimpleGraph V ↦ G.map σ) := fun _ _ h ↦ by
  simpa only [map_perm_symm_map] using congrArg (fun H : SimpleGraph V ↦ H.map σ.symm) h

private lemma perm_symm_class {σ : Equiv.Perm (VertexSet α N)} (hσ : ∀ v, (σ v).1 = v.1) :
    ∀ v, (σ.symm v).1 = v.1 := fun v ↦ by have := hσ (σ.symm v); simpa using this.symm

/-- Number of ordered adjacent vertex pairs `(p.1, p.2)` with `p.1` in class `a` and `p.2` in
class `b` equals `classCard α N a * k a b` in any $\mathbf{k}$-regular graph. -/
theorem card_adj_pairs_eq {G : SimpleGraph (VertexSet α N)} [DecidableRel G.Adj]
    (hG : IsKRegularGraph k α N G) (a b : Fin n) :
    (Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
      p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2).card = classCard α N a * k a b := by
  let Q := Finset.univ.filter fun x : VertexSet α N ↦ x.1 = a
  rw [show (Finset.univ.filter fun p : VertexSet α N × VertexSet α N ↦
        p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2) = Q.biUnion fun x ↦
        (Finset.univ.filter fun y : VertexSet α N ↦ y.1 = b ∧ G.Adj x y).image (x, ·) by
      ext ⟨x, y⟩; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨x, h1, y, ⟨h2, h3⟩, rfl, rfl⟩,
        fun ⟨_, h1, _, ⟨h2, h3⟩, rfl, rfl⟩ ↦ ⟨h1, h2, h3⟩⟩,
    Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          isKRegularGraph_iff_card.mp hG x b, (Finset.mem_filter.mp hx).2],
      Finset.sum_const, smul_eq_mul]
    congr 1; simpa [Q] using card_filter_class_eq (α := α) (N := N) (fun _ ↦ True) a
  · intro x₁ _ x₂ _ hne; exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm

/-- Class-preserving vertex permutations preserve membership in `kRegularGraphs k α N`. -/
theorem mem_kRegularGraphs_map_iff (σ : Equiv.Perm (VertexSet α N)) (hσ : ∀ v, (σ v).1 = v.1)
    (G : SimpleGraph (VertexSet α N)) :
    G.map σ ∈ kRegularGraphs k α N ↔ G ∈ kRegularGraphs k α N := by
  rw [mem_kRegularGraphs, mem_kRegularGraphs]
  exact (isKRegularGraph_iff_of_iso (SimpleGraph.Iso.map σ G) hσ).symm

/-- Class-preserving vertex permutations preserve the uniform law `randomKRegularMeasure k α N`. -/
theorem randomKRegularMeasure_preimage_map (σ : Equiv.Perm (VertexSet α N))
    (hσ : ∀ v, (σ v).1 = v.1) (A : Set (SimpleGraph (VertexSet α N))) :
    randomKRegularMeasure k α N ((fun G ↦ G.map σ) ⁻¹' A) = randomKRegularMeasure k α N A := by
  classical
  rw [randomKRegularMeasure_def, uniformFinsetMeasure_apply, uniformFinsetMeasure_apply]
  congr 1; refine congrArg Nat.cast <| Finset.card_bij (fun G _ ↦ G.map σ)
    (fun G hG ↦ Finset.mem_filter.mpr
      ⟨(mem_kRegularGraphs_map_iff σ hσ G).mpr (Finset.mem_filter.mp hG).1,
        (Finset.mem_filter.mp hG).2⟩)
    (fun _ _ _ _ h ↦ map_perm_injective σ h) fun G hG ↦ ?_
  have hinv : (G.map σ.symm).map σ = G := by
    simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm G
  refine ⟨G.map σ.symm, Finset.mem_filter.mpr ⟨(mem_kRegularGraphs_map_iff σ.symm
    (perm_symm_class hσ) G).mpr (Finset.mem_filter.mp hG).1, ?_⟩, hinv⟩
  change (G.map σ.symm).map σ ∈ A; rw [hinv]; exact (Finset.mem_filter.mp hG).2

/-- Expectations under `randomKRegularMeasure k α N` are invariant under class-preserving
permutations. -/
theorem integral_randomKRegularMeasure_map (σ : Equiv.Perm (VertexSet α N))
    (hσ : ∀ v, (σ v).1 = v.1) (F : SimpleGraph (VertexSet α N) → ℝ) :
    ∫ G, F (G.map σ) ∂randomKRegularMeasure k α N = ∫ G, F G ∂randomKRegularMeasure k α N := by
  rw [randomKRegularMeasure_def, integral_uniformFinsetMeasure, integral_uniformFinsetMeasure]
  congr 1
  exact Finset.sum_bij (fun G _ ↦ G.map σ) (fun G hG ↦ (mem_kRegularGraphs_map_iff σ hσ G).mpr hG)
    (fun _ _ _ _ h ↦ map_perm_injective σ h) (fun G hG ↦ ⟨G.map σ.symm,
      (mem_kRegularGraphs_map_iff σ.symm (perm_symm_class hσ) G).mpr hG,
      by simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm G⟩) (fun _ _ ↦ rfl)

/-- Any test function of the single-site magnetization has identical expectation at all vertices
belonging to the same class `a`. -/
theorem sum_graphMagnetization_const_class (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (f : ℝ → ℝ) (a : Fin n) (idx₁ idx₂ : Fin (classCard α N a)) :
    ∫ G, f (graphMagnetization Sigma.fst G β h ⟨a, idx₁⟩) ∂randomKRegularMeasure k α N =
      ∫ G, f (graphMagnetization Sigma.fst G β h ⟨a, idx₂⟩) ∂randomKRegularMeasure k α N := by
  let u₁ : VertexSet α N := ⟨a, idx₁⟩; let u₂ : VertexSet α N := ⟨a, idx₂⟩
  let σ : Equiv.Perm (VertexSet α N) := Equiv.swap u₁ u₂
  have hσ : ∀ v, (σ v).1 = v.1 := swap_preserves_class rfl
  rw [← integral_randomKRegularMeasure_map σ hσ
    (fun G ↦ f (graphMagnetization Sigma.fst G β h u₂))]
  congr 1; ext G; have hiso := graphMagnetization_iso (SimpleGraph.Iso.map σ G) hσ β h u₁
  simpa only [SimpleGraph.Iso.map_apply, σ, Equiv.swap_apply_left] using congrArg f hiso

private lemma map_real_eq_of_preimage {Ω₁ Ω₂ : Type*}
    (μ₁ : @Measure Ω₁ ⊤) (μ₂ : @Measure Ω₂ ⊤) (Φ : Ω₁ → Ω₂)
    (hpre : ∀ A : Set Ω₂, μ₁ (Φ ⁻¹' A) = μ₂ A)
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hcomp : ∀ x, X₁ x = X₂ (Φ x)) :
    @Measure.map _ ℝ ⊤ inferInstance X₁ μ₁ = @Measure.map _ ℝ ⊤ inferInstance X₂ μ₂ := by
  ext s hs
  rw [Measure.map_apply (mα := ⊤) (fun _ _ ↦ trivial) hs,
    Measure.map_apply (mα := ⊤) (fun _ _ ↦ trivial) hs,
    show X₁ ⁻¹' s = Φ ⁻¹' (X₂ ⁻¹' s) by ext x; simp [hcomp]]
  exact hpre (X₂ ⁻¹' s)

private lemma eLpNorm_map_eq_of_preimage {Ω₁ Ω₂ : Type*}
    (μ₁ : @Measure Ω₁ ⊤) (μ₂ : @Measure Ω₂ ⊤) (Φ : Ω₁ → Ω₂)
    (hpre : ∀ A : Set Ω₂, μ₁ (Φ ⁻¹' A) = μ₂ A) (F : Ω₂ → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ F (Φ x)) p μ₁ = eLpNorm F p μ₂ := by
  have hmap : @Measure.map Ω₁ Ω₂ ⊤ ⊤ Φ μ₁ = μ₂ := @Measure.ext Ω₂ ⊤ _ _ fun A hA ↦ by
    rw [Measure.map_apply (mα := ⊤) (mβ := ⊤) (μ := μ₁) (f := Φ) (s := A)
      (fun _ _ ↦ trivial) hA, hpre]
  rw [← hmap]
  exact (eLpNorm_map_measure (m0 := ⊤) (mβ := ⊤) (f := Φ) (g := F)
    (Measurable.stronglyMeasurable (mα := ⊤) (f := F) fun _ _ ↦ trivial).aestronglyMeasurable
    (@Measurable.aemeasurable Ω₁ Ω₂ ⊤ ⊤ Φ μ₁ fun _ _ ↦ trivial)).symm

/-- Every vertex belonging to the same class has the same spin-magnetization distribution under
`randomKRegularMeasure k α N`. -/
theorem same_dist_graphMagnetization (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    {u₁ u₂ : VertexSet α N} (hu : u₁.1 = u₂.1) :
    @Measure.map _ ℝ ⊤ inferInstance (fun G ↦ graphMagnetization Sigma.fst G β h u₁)
        (randomKRegularMeasure k α N) =
      @Measure.map _ ℝ ⊤ inferInstance (fun G ↦ graphMagnetization Sigma.fst G β h u₂)
        (randomKRegularMeasure k α N) := by
  let σ : Equiv.Perm (VertexSet α N) := Equiv.swap u₁ u₂
  have hσ : ∀ v, (σ v).1 = v.1 := swap_preserves_class hu
  refine map_real_eq_of_preimage (randomKRegularMeasure k α N) (randomKRegularMeasure k α N)
    (fun G ↦ G.map σ) (randomKRegularMeasure_preimage_map σ hσ) fun G ↦ ?_
  have hiso := graphMagnetization_iso (SimpleGraph.Iso.map σ G) hσ β h u₁
  simpa only [SimpleGraph.Iso.map_apply, σ, Equiv.swap_apply_left] using hiso

/-- Any real observable of the single-site magnetization has equal $L^p$ seminorm at all vertices
belonging to the same class under `randomKRegularMeasure k α N`. -/
theorem eLpNorm_graphMagnetization_eq (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (f : ℝ → ℝ) (p : ℝ≥0∞) {u₁ u₂ : VertexSet α N} (hu : u₁.1 = u₂.1) :
    eLpNorm (fun G ↦ f (graphMagnetization Sigma.fst G β h u₁)) p (randomKRegularMeasure k α N) =
      eLpNorm (fun G ↦ f (graphMagnetization Sigma.fst G β h u₂)) p
        (randomKRegularMeasure k α N) := by
  let σ : Equiv.Perm (VertexSet α N) := Equiv.swap u₁ u₂
  have hσ : ∀ v, (σ v).1 = v.1 := swap_preserves_class hu
  have heq : (fun G ↦ f (graphMagnetization Sigma.fst G β h u₁)) =
      fun G ↦ f (graphMagnetization Sigma.fst (G.map σ) β h u₂) := by
    ext G; have hiso := graphMagnetization_iso (SimpleGraph.Iso.map σ G) hσ β h u₁
    simpa only [SimpleGraph.Iso.map_apply, σ, Equiv.swap_apply_left] using congrArg f hiso
  rw [heq]
  exact eLpNorm_map_eq_of_preimage (randomKRegularMeasure k α N) (randomKRegularMeasure k α N)
    (fun G ↦ G.map σ) (randomKRegularMeasure_preimage_map σ hσ)
    (fun G ↦ f (graphMagnetization Sigma.fst G β h u₂)) p

/-- Undirected edges of `G` connecting a vertex of class `a` with a vertex of class `b`. -/
noncomputable def classEdges (G : SimpleGraph (VertexSet α N)) (a b : Fin n) :
    Finset (Sym2 (VertexSet α N)) := by
  classical exact G.edgeFinset.filter fun e ↦ e.map Sigma.fst = s(a, b)
@[simp] theorem mem_classEdges {G : SimpleGraph (VertexSet α N)} {a b : Fin n}
    {e : Sym2 (VertexSet α N)} :
    e ∈ classEdges G a b ↔ e ∈ G.edgeSet ∧ e.map Sigma.fst = s(a, b) := by
  classical simp [classEdges]
/-- Symmetry of `classEdges` in its two class arguments. -/
theorem classEdges_symm (G : SimpleGraph (VertexSet α N)) (a b : Fin n) :
    classEdges G a b = classEdges G b a := by ext e; simp [Sym2.eq_swap]

/-- Exact relation `(if a = b then 2 else 1) * |classEdges G a b| = N_a * k a b` in any
$\mathbf{k}$-regular graph `G`. -/
theorem card_classEdges_mul {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    (a b : Fin n) :
    (if a = b then 2 else 1) * (classEdges G a b).card = classCard α N a * k a b := by
  classical
  let P := (Finset.univ : Finset (VertexSet α N × VertexSet α N)).filter fun p ↦
    p.1.1 = a ∧ p.2.1 = b ∧ G.Adj p.1 p.2
  rw [← card_adj_pairs_eq hG a b, Finset.card_eq_sum_card_fiberwise
    (f := fun p : VertexSet α N × VertexSet α N ↦ s(p.1, p.2)) (t := classEdges G a b)
    (fun p hp ↦ by
      obtain ⟨_, h1, h2, hadj⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_coe.mpr (mem_classEdges.mpr ⟨hadj, by simp [h1, h2]⟩))]
  have hfib : ∀ e ∈ classEdges G a b,
      (P.filter fun p ↦ s(p.1, p.2) = e).card = if a = b then 2 else 1 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hadj, hcls⟩ := mem_classEdges.mp he; rw [Sym2.map_mk, Sym2.eq_iff] at hcls
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]
        have hx : x.1 = a := by rcases hcls with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
        have hy : y.1 = a := by rcases hcls with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        rw [show P.filter (fun p ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} by
          ext ⟨u, v⟩; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim
            (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨hx, hy, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩)
            (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨hy, hx, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩,
          Finset.card_pair fun h ↦ G.ne_of_adj hadj (Prod.mk.inj h).1]
      · have hone : ∀ {p q : VertexSet α N}, p.1 = a → q.1 = b → G.Adj p q →
            (P.filter fun r ↦ s(r.1, r.2) = s(p, q)).card = 1 := fun {p q} hp hq hpq ↦ by
          rw [show P.filter (fun r ↦ s(r.1, r.2) = s(p, q)) = {(p, q)} by
            ext ⟨u, v⟩; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
              Finset.mem_singleton, Prod.mk.injEq]
            exact ⟨fun ⟨⟨hu, _, _⟩, h⟩ ↦ h.elim id fun ⟨h1, _⟩ ↦
                absurd (hu.symm.trans (h1 ▸ hq)) hab,
              fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact ⟨⟨hp, hq, hpq⟩, Or.inl ⟨rfl, rfl⟩⟩⟩,
            Finset.card_singleton]
        simp only [hab, ↓reduceIte]
        rcases hcls with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hone hx hy hadj
        · rw [Sym2.eq_swap]; exact hone hy hx hadj.symm
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exact cardinality of `classEdges G a b` in any $\mathbf{k}$-regular graph `G`. -/
theorem card_classEdges {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    (a b : Fin n) :
    (classEdges G a b).card = classCard α N a * k a b / (if a = b then 2 else 1) := by
  rw [← card_classEdges_mul hG a b, Nat.mul_div_cancel_left _ (by split_ifs <;> omega)]

/-- Real-valued cardinality formula for `classEdges G a b` in any $\mathbf{k}$-regular graph. -/
theorem card_classEdges_cast_real {G : SimpleGraph (VertexSet α N)} (hG : IsKRegularGraph k α N G)
    (a b : Fin n) :
    ((classEdges G a b).card : ℝ) =
      (classCard α N a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1) := by
  have hmul : (((if a = b then 2 else 1) * (classEdges G a b).card : ℕ) : ℝ) =
      ((classCard α N a * k a b : ℕ) : ℝ) := by exact_mod_cast card_classEdges_mul hG a b
  push_cast at hmul
  have hmul' : (if a = b then (2 : ℝ) else 1) * ((classEdges G a b).card : ℝ) =
      (classCard α N a : ℝ) * (k a b : ℝ) := by split_ifs at hmul ⊢ <;> simpa using hmul
  exact (eq_div_iff (by split_ifs <;> norm_num)).mpr (by linarith)

/-- Two-point spin correlation evaluated on an undirected edge `e : Sym2 V`. -/
noncomputable def edgeTwoPointCorr {V : Type*} [Fintype V] (cls : V → Fin n)
    (G : SimpleGraph V) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨graphTwoPointCorr cls G β h, graphTwoPointCorr_symm cls G β h⟩ e
theorem edgeTwoPointCorr_def {V : Type*} [Fintype V] (cls : V → Fin n)
    (G : SimpleGraph V) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (e : Sym2 V) :
    edgeTwoPointCorr cls G β h e =
      Sym2.lift ⟨graphTwoPointCorr cls G β h, graphTwoPointCorr_symm cls G β h⟩ e := rfl
@[simp] theorem edgeTwoPointCorr_mk {V : Type*} [Fintype V] (cls : V → Fin n)
    (G : SimpleGraph V) (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) (i j : V) :
    edgeTwoPointCorr cls G β h s(i, j) = graphTwoPointCorr cls G β h i j := rfl

private lemma exists_classPreserving_perm_pair {x₁ y₁ x₂ y₂ : VertexSet α N}
    (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂) :
    ∃ σ : Equiv.Perm (VertexSet α N), (∀ v, (σ v).1 = v.1) ∧ σ x₁ = x₂ ∧ σ y₁ = y₂ := by
  let σ₁ : Equiv.Perm (VertexSet α N) := Equiv.swap x₁ x₂
  have hσ₁ := swap_preserves_class hx
  have hne' : x₂ ≠ σ₁ y₁ := fun heq ↦ h1 (σ₁.injective (by
    change σ₁ x₁ = σ₁ y₁; rw [Equiv.swap_apply_left, heq]))
  refine ⟨σ₁.trans (Equiv.swap (σ₁ y₁) y₂),
    fun v ↦ (swap_preserves_class ((hσ₁ y₁).trans hy) (σ₁ v)).trans (hσ₁ v), ?_,
    Equiv.swap_apply_left (σ₁ y₁) y₂⟩
  change Equiv.swap (σ₁ y₁) y₂ (σ₁ x₁) = x₂
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne' h2]

private lemma exists_classPreserving_perm_sym2 {u₁ v₁ u₂ v₂ : VertexSet α N}
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (hcls : s(u₁.1, v₁.1) = s(u₂.1, v₂.1)) :
    ∃ σ : Equiv.Perm (VertexSet α N), (∀ w, (σ w).1 = w.1) ∧ s(σ u₁, σ v₁) = s(u₂, v₂) := by
  rw [Sym2.eq_iff] at hcls
  rcases hcls with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨σ, hσ, h1', h2'⟩ := exists_classPreserving_perm_pair hx hy h1 h2
    exact ⟨σ, hσ, by rw [h1', h2']⟩
  · obtain ⟨σ, hσ, h1', h2'⟩ := exists_classPreserving_perm_pair hx hy h1 h2.symm
    exact ⟨σ, hσ, by rw [h1', h2', Sym2.eq_swap]⟩

private lemma graphTwoPointCorr_map_of_sym2 {σ : Equiv.Perm (VertexSet α N)}
    (hσ : ∀ w, (σ w).1 = w.1) {u₁ v₁ u₂ v₂ : VertexSet α N}
    (hσe : s(σ u₁, σ v₁) = s(u₂, v₂)) (G : SimpleGraph (VertexSet α N))
    (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ) :
    graphTwoPointCorr Sigma.fst (G.map σ) β h u₂ v₂ =
      graphTwoPointCorr Sigma.fst G β h u₁ v₁ := by
  have hiso := graphTwoPointCorr_iso (SimpleGraph.Iso.map σ G) hσ β h u₁ v₁
  rcases Sym2.eq_iff.mp hσe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hiso.symm
  · rw [← h1, ← h2, graphTwoPointCorr_symm]; exact hiso.symm

private lemma mem_kRegularGraphsWithEdge_map_iff {σ : Equiv.Perm (VertexSet α N)}
    (hσ : ∀ w, (σ w).1 = w.1) {u₁ v₁ u₂ v₂ : VertexSet α N}
    (hσe : s(σ u₁, σ v₁) = s(u₂, v₂)) (G : SimpleGraph (VertexSet α N)) :
    G.map σ ∈ kRegularGraphsWithEdge k α N u₂ v₂ ↔
      G ∈ kRegularGraphsWithEdge k α N u₁ v₁ := by
  rw [mem_kRegularGraphsWithEdge, mem_kRegularGraphsWithEdge,
    ← isKRegularGraph_iff_of_iso (SimpleGraph.Iso.map σ G) hσ,
    ← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeSet, ← hσe]
  exact and_congr_right fun _ ↦ (SimpleGraph.Iso.map σ G).map_adj_iff

/-- Class-preserving permutations taking `{u₁, v₁}` to `{u₂, v₂}` relate the corresponding
edge-conditioned uniform measures `randomKRegularEdgeMeasure`. -/
theorem randomKRegularEdgeMeasure_preimage_map (σ : Equiv.Perm (VertexSet α N))
    (hσ : ∀ w, (σ w).1 = w.1) {u₁ v₁ u₂ v₂ : VertexSet α N}
    (hσe : s(σ u₁, σ v₁) = s(u₂, v₂)) (A : Set (SimpleGraph (VertexSet α N))) :
    randomKRegularEdgeMeasure k α N u₁ v₁ ((fun G ↦ G.map σ) ⁻¹' A) =
      randomKRegularEdgeMeasure k α N u₂ v₂ A := by
  classical
  rw [randomKRegularEdgeMeasure_def, randomKRegularEdgeMeasure_def,
    uniformFinsetMeasure_apply, uniformFinsetMeasure_apply]
  have hcard : (kRegularGraphsWithEdge k α N u₁ v₁).card =
      (kRegularGraphsWithEdge k α N u₂ v₂).card :=
    Finset.card_bij (fun G _ ↦ G.map σ)
      (fun G hG ↦ (mem_kRegularGraphsWithEdge_map_iff hσ hσe G).mpr hG)
      (fun _ _ _ _ h ↦ map_perm_injective σ h) fun H hH ↦ by
        have hinv : (H.map σ.symm).map σ = H := by
          simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm H
        exact ⟨H.map σ.symm, (mem_kRegularGraphsWithEdge_map_iff hσ hσe (H.map σ.symm)).mp
          (hinv.symm ▸ hH), hinv⟩
  rw [hcard]; congr 1
  refine congrArg Nat.cast <| Finset.card_bij (fun G _ ↦ G.map σ)
    (fun G hG ↦ Finset.mem_filter.mpr
      ⟨(mem_kRegularGraphsWithEdge_map_iff hσ hσe G).mpr (Finset.mem_filter.mp hG).1,
        (Finset.mem_filter.mp hG).2⟩)
    (fun _ _ _ _ h ↦ map_perm_injective σ h) fun H hH ↦ ?_
  have hinv : (H.map σ.symm).map σ = H := by
    simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm H
  refine ⟨H.map σ.symm, Finset.mem_filter.mpr
    ⟨(mem_kRegularGraphsWithEdge_map_iff hσ hσe (H.map σ.symm)).mp
      (hinv.symm ▸ (Finset.mem_filter.mp hH).1), ?_⟩, hinv⟩
  change (H.map σ.symm).map σ ∈ A; rw [hinv]; exact (Finset.mem_filter.mp hH).2

/-- Expectations under `randomKRegularEdgeMeasure` transport along class-preserving permutations
identifying the conditioned edge. -/
theorem integral_randomKRegularEdgeMeasure_map (σ : Equiv.Perm (VertexSet α N))
    (hσ : ∀ w, (σ w).1 = w.1) {u₁ v₁ u₂ v₂ : VertexSet α N}
    (hσe : s(σ u₁, σ v₁) = s(u₂, v₂)) (F : SimpleGraph (VertexSet α N) → ℝ) :
    ∫ G, F (G.map σ) ∂randomKRegularEdgeMeasure k α N u₁ v₁ =
      ∫ G, F G ∂randomKRegularEdgeMeasure k α N u₂ v₂ := by
  rw [randomKRegularEdgeMeasure_def, randomKRegularEdgeMeasure_def,
    integral_uniformFinsetMeasure, integral_uniformFinsetMeasure]
  have hcard : (kRegularGraphsWithEdge k α N u₁ v₁).card =
      (kRegularGraphsWithEdge k α N u₂ v₂).card :=
    Finset.card_bij (fun G _ ↦ G.map σ)
      (fun G hG ↦ (mem_kRegularGraphsWithEdge_map_iff hσ hσe G).mpr hG)
      (fun _ _ _ _ h ↦ map_perm_injective σ h) fun H hH ↦ by
        have hinv : (H.map σ.symm).map σ = H := by
          simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm H
        exact ⟨H.map σ.symm, (mem_kRegularGraphsWithEdge_map_iff hσ hσe (H.map σ.symm)).mp
          (hinv.symm ▸ hH), hinv⟩
  rw [hcard]; congr 1
  exact Finset.sum_bij (fun G _ ↦ G.map σ)
    (fun G hG ↦ (mem_kRegularGraphsWithEdge_map_iff hσ hσe G).mpr hG)
    (fun _ _ _ _ h ↦ map_perm_injective σ h) (fun H hH ↦ by
      have hinv : (H.map σ.symm).map σ = H := by
        simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm H
      exact ⟨H.map σ.symm, (mem_kRegularGraphsWithEdge_map_iff hσ hσe (H.map σ.symm)).mp
        (hinv.symm ▸ hH), hinv⟩)
    (fun _ _ ↦ rfl)

/-- Every conditioned edge `{u₁, v₁}` with endpoints in the same pair of classes as `{u₂, v₂}`
has the same two-point correlation distribution under `randomKRegularEdgeMeasure`. -/
theorem same_dist_graphTwoPointCorr (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    {u₁ v₁ u₂ v₂ : VertexSet α N} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hcls : s(u₁.1, v₁.1) = s(u₂.1, v₂.1)) :
    @Measure.map _ ℝ ⊤ inferInstance (fun G ↦ graphTwoPointCorr Sigma.fst G β h u₁ v₁)
        (randomKRegularEdgeMeasure k α N u₁ v₁) =
      @Measure.map _ ℝ ⊤ inferInstance (fun G ↦ graphTwoPointCorr Sigma.fst G β h u₂ v₂)
        (randomKRegularEdgeMeasure k α N u₂ v₂) := by
  obtain ⟨σ, hσ, hσe⟩ := exists_classPreserving_perm_sym2 h1 h2 hcls
  exact map_real_eq_of_preimage (randomKRegularEdgeMeasure k α N u₁ v₁)
    (randomKRegularEdgeMeasure k α N u₂ v₂) (fun G ↦ G.map σ)
    (randomKRegularEdgeMeasure_preimage_map σ hσ hσe)
    fun G ↦ (graphTwoPointCorr_map_of_sym2 hσ hσe G β h).symm

/-- Any real observable of the two-point spin correlation has equal $L^p$ seminorm under
`randomKRegularEdgeMeasure` for edges connecting the same pair of classes. -/
theorem eLpNorm_graphTwoPointCorr_edge_eq (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (f : ℝ → ℝ) (p : ℝ≥0∞) {u₁ v₁ u₂ v₂ : VertexSet α N} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hcls : s(u₁.1, v₁.1) = s(u₂.1, v₂.1)) :
    eLpNorm (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₁ v₁)) p
        (randomKRegularEdgeMeasure k α N u₁ v₁) =
      eLpNorm (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₂ v₂)) p
        (randomKRegularEdgeMeasure k α N u₂ v₂) := by
  obtain ⟨σ, hσ, hσe⟩ := exists_classPreserving_perm_sym2 h1 h2 hcls
  have heq : (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₁ v₁)) =
      fun G ↦ f (graphTwoPointCorr Sigma.fst (G.map σ) β h u₂ v₂) := by
    ext G; exact congrArg f (graphTwoPointCorr_map_of_sym2 hσ hσe G β h).symm
  rw [heq]
  exact eLpNorm_map_eq_of_preimage (randomKRegularEdgeMeasure k α N u₁ v₁)
    (randomKRegularEdgeMeasure k α N u₂ v₂) (fun G ↦ G.map σ)
    (randomKRegularEdgeMeasure_preimage_map σ hσ hσe)
    (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₂ v₂)) p

/-- Any two pairs of distinct vertices belonging to the same pair of classes have the same
two-point correlation distribution under `randomKRegularMeasure k α N`. -/
theorem same_dist_graphTwoPointCorr_randomKRegularMeasure (β : Matrix (Fin n) (Fin n) ℝ)
    (h : Fin n → ℝ) {u₁ v₁ u₂ v₂ : VertexSet α N} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hcls : s(u₁.1, v₁.1) = s(u₂.1, v₂.1)) :
    @Measure.map _ ℝ ⊤ inferInstance (fun G ↦ graphTwoPointCorr Sigma.fst G β h u₁ v₁)
        (randomKRegularMeasure k α N) =
      @Measure.map _ ℝ ⊤ inferInstance (fun G ↦ graphTwoPointCorr Sigma.fst G β h u₂ v₂)
        (randomKRegularMeasure k α N) := by
  obtain ⟨σ, hσ, hσe⟩ := exists_classPreserving_perm_sym2 h1 h2 hcls
  exact map_real_eq_of_preimage (randomKRegularMeasure k α N) (randomKRegularMeasure k α N)
    (fun G ↦ G.map σ) (randomKRegularMeasure_preimage_map σ hσ)
    fun G ↦ (graphTwoPointCorr_map_of_sym2 hσ hσe G β h).symm

/-- Any real observable of the two-point spin correlation has equal $L^p$ seminorm under
`randomKRegularMeasure k α N` for pairs of distinct vertices in the same pair of classes. -/
theorem eLpNorm_graphTwoPointCorr_eq (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (f : ℝ → ℝ) (p : ℝ≥0∞) {u₁ v₁ u₂ v₂ : VertexSet α N} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hcls : s(u₁.1, v₁.1) = s(u₂.1, v₂.1)) :
    eLpNorm (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₁ v₁)) p
        (randomKRegularMeasure k α N) =
      eLpNorm (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₂ v₂)) p
        (randomKRegularMeasure k α N) := by
  obtain ⟨σ, hσ, hσe⟩ := exists_classPreserving_perm_sym2 h1 h2 hcls
  have heq : (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₁ v₁)) =
      fun G ↦ f (graphTwoPointCorr Sigma.fst (G.map σ) β h u₂ v₂) := by
    ext G; exact congrArg f (graphTwoPointCorr_map_of_sym2 hσ hσe G β h).symm
  rw [heq]
  exact eLpNorm_map_eq_of_preimage (randomKRegularMeasure k α N) (randomKRegularMeasure k α N)
    (fun G ↦ G.map σ) (randomKRegularMeasure_preimage_map σ hσ)
    (fun G ↦ f (graphTwoPointCorr Sigma.fst G β h u₂ v₂)) p

/-- Exact double-counting identity relating the expected edge sum of any function of the two-point
spin correlation on `(a, b)`-class edges under `randomKRegularMeasure` to the conditional
expectation on a fixed pair of vertices under `randomKRegularEdgeMeasure`. -/
theorem sum_graphTwoPointCorr_edge_identity (β : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℝ)
    (f : ℝ → ℝ) (a b : Fin n) (u : Fin (classCard α N a)) (v : Fin (classCard α N b))
    (huv : (⟨a, u⟩ : VertexSet α N) ≠ ⟨b, v⟩) :
    ∫ G, (∑ e ∈ classEdges G a b, f (edgeTwoPointCorr Sigma.fst G β h e))
        ∂randomKRegularMeasure k α N =
      ((classCard α N a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)) *
        ∫ G, f (graphTwoPointCorr Sigma.fst G β h ⟨a, u⟩ ⟨b, v⟩)
          ∂randomKRegularEdgeMeasure k α N ⟨a, u⟩ ⟨b, v⟩ := by
  classical
  let U : VertexSet α N := ⟨a, u⟩; let V₀ : VertexSet α N := ⟨b, v⟩
  let Ω := kRegularGraphs k α N; let Ωe := kRegularGraphsWithEdge k α N U V₀
  let Eall : Finset (Sym2 (VertexSet α N)) :=
    Finset.univ.filter fun e ↦ ¬ e.IsDiag ∧ e.map Sigma.fst = s(a, b)
  set Cab : ℝ := (classCard α N a : ℝ) * (k a b : ℝ) / (if a = b then (2 : ℝ) else 1)
  rw [randomKRegularMeasure_def, randomKRegularEdgeMeasure_def,
    integral_uniformFinsetMeasure, integral_uniformFinsetMeasure]
  have hsymm_edge : ∀ e ∈ Eall, (Ω.filter fun G ↦ e ∈ G.edgeSet).card = Ωe.card ∧
      ∑ G ∈ Ω.filter (fun G ↦ e ∈ G.edgeSet), f (edgeTwoPointCorr Sigma.fst G β h e) =
        ∑ G ∈ Ωe, f (graphTwoPointCorr Sigma.fst G β h U V₀) := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨_, hnd, hcls⟩ := Finset.mem_filter.mp he
      have hxy : x ≠ y := by rwa [Sym2.mk_isDiag_iff] at hnd
      obtain ⟨σ, hσ, hσe⟩ := exists_classPreserving_perm_sym2 huv hxy hcls.symm
      have hmaps : ∀ G ∈ Ωe, G.map σ ∈ Ω.filter fun H ↦ s(x, y) ∈ H.edgeSet := fun G hG ↦ by
        obtain ⟨hGreg, hadj⟩ := mem_kRegularGraphsWithEdge.mp hG
        refine Finset.mem_filter.mpr
          ⟨(mem_kRegularGraphs_map_iff σ hσ G).mpr (mem_kRegularGraphs.mpr hGreg), ?_⟩
        rw [← hσe]; exact (SimpleGraph.Iso.map σ G).map_adj_iff.mpr hadj
      have hsurj : ∀ H ∈ Ω.filter fun H ↦ s(x, y) ∈ H.edgeSet,
          ∃ G, ∃ (_ : G ∈ Ωe), G.map σ = H := fun H hH ↦ by
        obtain ⟨hHmem, hadj⟩ := Finset.mem_filter.mp hH
        refine ⟨H.map σ.symm, mem_kRegularGraphsWithEdge.mpr ⟨mem_kRegularGraphs.mp
          ((mem_kRegularGraphs_map_iff σ.symm (perm_symm_class hσ) H).mpr hHmem), ?_⟩,
          by simpa only [Equiv.symm_symm] using map_perm_symm_map σ.symm H⟩
        have hadj' : H.Adj (σ U) (σ V₀) := by rw [← SimpleGraph.mem_edgeSet, hσe]; exact hadj
        simpa using (SimpleGraph.Iso.map σ.symm H).map_adj_iff.mpr hadj'
      exact ⟨(Finset.card_bij (fun G _ ↦ G.map σ) hmaps (fun _ _ _ _ h ↦ map_perm_injective σ h)
          hsurj).symm, (Finset.sum_bij (fun G _ ↦ G.map σ) hmaps
          (fun _ _ _ _ h ↦ map_perm_injective σ h) hsurj fun G _ ↦ by
            rw [← hσe, edgeTwoPointCorr_mk]
            exact congrArg f (graphTwoPointCorr_iso (SimpleGraph.Iso.map σ G) hσ β h U V₀)).symm⟩
  have hswap : ∀ g : SimpleGraph (VertexSet α N) → Sym2 (VertexSet α N) → ℝ,
      ∑ G ∈ Ω, ∑ e ∈ classEdges G a b, g G e =
        ∑ e ∈ Eall, ∑ G ∈ Ω.filter fun G ↦ e ∈ G.edgeSet, g G e := fun g ↦ by
    have hce : ∀ G, classEdges G a b = Eall.filter (· ∈ G.edgeSet) := fun G ↦ by
      ext e; simp only [mem_classEdges, Eall, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨G.not_isDiag_of_mem_edgeSet h1, h2⟩, h1⟩,
        fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
    calc _ = ∑ G ∈ Ω, ∑ e ∈ Eall, if e ∈ G.edgeSet then g G e else 0 :=
            Finset.sum_congr rfl fun G _ ↦ by rw [hce G, Finset.sum_filter]
      _ = ∑ e ∈ Eall, ∑ G ∈ Ω, if e ∈ G.edgeSet then g G e else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm
  have hcount : (Ω.card : ℝ) * Cab = (Eall.card : ℝ) * (Ωe.card : ℝ) := by
    have h1 := hswap (fun _ _ ↦ (1 : ℝ))
    rw [Finset.sum_congr rfl (fun G hG ↦ by
          simpa using card_classEdges_cast_real (mem_kRegularGraphs.mp hG) a b),
      Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl (g := fun _ ↦ (Ωe.card : ℝ)) (fun e he ↦ by
        simp [(hsymm_edge e he).1]),
      Finset.sum_const, nsmul_eq_mul] at h1; exact h1
  have hval : ∑ G ∈ Ω, ∑ e ∈ classEdges G a b, f (edgeTwoPointCorr Sigma.fst G β h e) =
      (Eall.card : ℝ) * ∑ G ∈ Ωe, f (graphTwoPointCorr Sigma.fst G β h U V₀) := by
    rw [hswap, Finset.sum_congr rfl fun e he ↦ (hsymm_edge e he).2, Finset.sum_const, nsmul_eq_mul]
  change (Ω.card : ℝ)⁻¹ * ∑ G ∈ Ω, ∑ e ∈ classEdges G a b, f (edgeTwoPointCorr Sigma.fst G β h e) =
    Cab * ((Ωe.card : ℝ)⁻¹ * ∑ G ∈ Ωe, f (graphTwoPointCorr Sigma.fst G β h U V₀))
  rw [hval]
  by_cases hΩ0 : Ω.card = 0
  · have hΩe0 : Ωe = ∅ := Finset.eq_empty_of_forall_notMem fun G hG ↦ by
      have hGmem : G ∈ Ω := mem_kRegularGraphs.mpr (mem_kRegularGraphsWithEdge.mp hG).1
      rw [Finset.card_eq_zero.mp hΩ0] at hGmem
      exact Finset.notMem_empty G hGmem
    rw [hΩ0, hΩe0]; simp
  · by_cases hΩe0 : Ωe.card = 0
    · rw [Finset.card_eq_zero.mp hΩe0]; simp
    · have hratio : (Ω.card : ℝ)⁻¹ * (Eall.card : ℝ) = Cab * (Ωe.card : ℝ)⁻¹ := by
        field_simp [Nat.cast_ne_zero.mpr hΩ0, Nat.cast_ne_zero.mpr hΩe0]; linarith
      linear_combination hratio * ∑ G ∈ Ωe, f (graphTwoPointCorr Sigma.fst G β h U V₀)

end Symmetry

end Papers.arxiv_2403_14307
