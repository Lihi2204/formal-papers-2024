module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dev Chheda, Ram Goel, Eddie Qiao, "Number
   of Independent Sets in Regular and Irregular Graphs: A 31 Year Journey", arXiv:2405.18815
   (v2), https://arxiv.org/abs/2405.18815. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_18815.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sah–Sawhney–Stoner–Zhao Product Functionals and Evaluations

Upper-bound and lower-bound product functionals `sahUpperProd`, `sahUpperWithIso`,
`bigraphUpperProd`, `bigraphUpperWithIso`, and `sahLowerProd` for `arXiv:2405.18815v2`, together
with degree-bridge lemmas, isomorphism invariance, bipartite double-cover squaring
$j(G \times K_2) = j(G)^2$, and closed forms on $K_{a,b}$, regular graphs, and cliques $K_n$.

## Main declarations

- **Edge & vertex factors**: `sahEdgeFactor`, `sahUpperProd`, `sahUpperWithIso`,
  `bigraphPairFactor`, `bigraphUpperProd`, `bigraphUpperWithIso`, `sahLowerProd`.
- **Invariance & double-cover squaring**: `sahUpperProd_congr_iso`, `sahUpperWithIso_congr_iso`,
  `sahUpperProd_bipartiteDoubleCover`, `sahUpperWithIso_bipartiteDoubleCover`,
  `sahLowerProd_congr_iso`.
- **Exact evaluations**: `sahUpperProd_regular`, `bigraphUpperProd_completeBipartiteGraph`,
  `sahUpperProd_completeBipartiteGraph`, `sahLowerProd_top`.

## Source correspondence

- `main.tex:103-120, 331-363, 461-508`: upper/lower bound RHS products $j(G)$, $P_G(\lambda, \mu)$
  edge products, $j(G \times K_2) = j(G)^2$, and clique/complete-bipartite evaluations.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_18815

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Sah Upper-Bound Edge Products and Double-Cover Squaring -/

section SahUpperFunctionals

variable {V W : Type*}

/-- Edge factor
$P_{K_{a,b}}(\lambda)^{1/(ab)} = ((1 + \lambda)^a + (1 + \lambda)^b - 1)^{1/(ab)}$. -/
noncomputable def sahEdgeFactor (lam : ℝ) (a b : ℕ) : ℝ :=
  ((1 + lam) ^ a + (1 + lam) ^ b - 1) ^ (1 / ((a : ℝ) * (b : ℝ)))

lemma sahEdgeFactor_def (lam : ℝ) (a b : ℕ) :
    sahEdgeFactor lam a b = ((1 + lam) ^ a + (1 + lam) ^ b - 1) ^ (1 / ((a : ℝ) * (b : ℝ))) := by
  rfl

lemma sahEdgeFactor_comm (lam : ℝ) (a b : ℕ) :
    sahEdgeFactor lam a b = sahEdgeFactor lam b a := by
  simp only [sahEdgeFactor_def, add_comm ((1 + lam) ^ a), mul_comm (a : ℝ)]

lemma sahEdgeFactor_pos {lam : ℝ} (hlam : 0 ≤ lam) (a b : ℕ) :
    0 < sahEdgeFactor lam a b := by
  rw [sahEdgeFactor_def]
  have h1 : 1 ≤ (1 + lam) ^ a := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ (1 + lam) ^ b := one_le_pow₀ (by linarith)
  exact Real.rpow_pos_of_pos (by linarith) _

lemma sahEdgeFactor_one (a b : ℕ) :
    sahEdgeFactor 1 a b = ((2 : ℝ) ^ a + (2 : ℝ) ^ b - 1) ^ (1 / ((a : ℝ) * (b : ℝ))) := by
  rw [sahEdgeFactor_def]
  norm_num

lemma sahEdgeFactor_one_eq_merrifieldSimmonsIndex (a b : ℕ) :
    sahEdgeFactor 1 a b =
      ((completeBipartiteGraph (Fin a) (Fin b)).merrifieldSimmonsIndex : ℝ) ^
        (1 / ((a : ℝ) * (b : ℝ))) := by
  rw [sahEdgeFactor_one, merrifieldSimmonsIndex_completeBipartiteGraph_unbalanced]
  have hpos : 1 ≤ 2 ^ a + 2 ^ b :=
    le_add_of_le_of_nonneg (Nat.one_le_pow _ _ (by decide)) (Nat.zero_le _)
  rw [Nat.cast_sub hpos, Nat.cast_add, Nat.cast_pow, Nat.cast_pow]
  norm_num

lemma sahEdgeFactor_eq_aeval_independencePolynomial (lam : ℝ) (a b : ℕ) :
    sahEdgeFactor lam a b =
      (Polynomial.aeval lam (completeBipartiteGraph (Fin a) (Fin b)).independencePolynomial) ^
        (1 / ((a : ℝ) * (b : ℝ))) := by
  rw [sahEdgeFactor_def, aeval_independencePolynomial_completeBipartiteGraph_unbalanced]

/-- Edge product RHS $\prod_{uv \in E(G)} P_{K_{d_u, d_v}}(\lambda)^{1/(d_u d_v)}$. -/
noncomputable def sahUpperProd [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ sahEdgeFactor lam (Nat.card (G.neighborSet u))
      (Nat.card (G.neighborSet v)), fun _ _ ↦ sahEdgeFactor_comm _ _ _⟩ e

lemma sahUpperProd_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    sahUpperProd G lam =
      by
        classical
        exact ∏ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ sahEdgeFactor lam (Nat.card (G.neighborSet u))
            (Nat.card (G.neighborSet v)), fun _ _ ↦ sahEdgeFactor_comm _ _ _⟩ e := by
  rfl

lemma sahUpperProd_eq_prod_degree [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    [Fintype G.edgeSet] (lam : ℝ) :
    sahUpperProd G lam =
      ∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ sahEdgeFactor lam (G.degree u) (G.degree v),
          fun _ _ ↦ sahEdgeFactor_comm _ _ _⟩ e := by
  classical
  rw [sahUpperProd_def]
  have hcard : ∀ v : V, Nat.card (G.neighborSet v) = G.degree v := fun v ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  refine Finset.prod_congr (by ext e; simp) fun e _ ↦ ?_
  induction e with | h u v =>
  change sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) =
    sahEdgeFactor lam (G.degree u) (G.degree v)
  rw [hcard u, hcard v]

lemma sahUpperProd_pos [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < sahUpperProd G lam := by
  classical
  rw [sahUpperProd_def]
  refine Finset.prod_pos fun e _ ↦ ?_
  induction e with | h u v =>
  exact sahEdgeFactor_pos hlam _ _

@[simp]
lemma sahUpperProd_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (lam : ℝ) :
    sahUpperProd G lam = 1 := by
  classical
  rw [sahUpperProd_def]
  have hemp : G.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e _
    induction e with | h u _ => exact isEmptyElim u
  rw [hemp, Finset.prod_empty]

lemma sahUpperProd_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : ℝ) :
    sahUpperProd G lam = sahUpperProd H lam := by
  classical
  rw [sahUpperProd_def, sahUpperProd_def]
  have hcard : ∀ v : V, Nat.card (G.neighborSet v) = Nat.card (H.neighborSet (e v)) := fun v ↦
    Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨e y, e.map_adj_iff.mpr hy⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using hz)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
  refine Finset.prod_bij (fun x _ ↦ Sym2.map e x) ?_ ?_ ?_ ?_
  · intro x hx
    induction x with | h u v =>
    exact H.mem_edgeFinset.mpr (e.map_adj_iff.mpr (G.mem_edgeFinset.mp hx))
  · intro x₁ _ x₂ _ heq
    exact (Sym2.map.injective e.injective) heq
  · intro y hy
    induction y with | h a b =>
    refine ⟨s(e.symm a, e.symm b), G.mem_edgeFinset.mpr (e.map_adj_iff.mp ?_), ?_⟩
    · simpa using H.mem_edgeFinset.mp hy
    · simp
  · intro x _
    induction x with | h u v =>
    change sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) =
      sahEdgeFactor lam (Nat.card (H.neighborSet (e u))) (Nat.card (H.neighborSet (e v)))
    rw [hcard u, hcard v]

lemma sahUpperProd_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    sahUpperProd G.bipartiteDoubleCover lam = sahUpperProd G lam ^ 2 := by
  classical
  rw [sahUpperProd_def, sahUpperProd_def, sq, ← Finset.prod_mul_distrib]
  have hcardL : ∀ v : V,
      Nat.card (G.bipartiteDoubleCover.neighborSet (.inl v)) = Nat.card (G.neighborSet v) :=
    fun v ↦ Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | .inr w, hw => ⟨w, hw⟩
          | .inl _, hw => False.elim (by simp at hw)
        invFun := fun ⟨w, hw⟩ ↦ ⟨.inr w, hw⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w <;> [exact False.elim (by simp at hx); rfl]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcardR : ∀ v : V,
      Nat.card (G.bipartiteDoubleCover.neighborSet (.inr v)) = Nat.card (G.neighborSet v) :=
    fun v ↦ Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | .inl w, hw => ⟨w, hw⟩
          | .inr _, hw => False.elim (by simp at hw)
        invFun := fun ⟨w, hw⟩ ↦ ⟨.inl w, hw⟩
        left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w <;> [rfl; exact False.elim (by simp at hx)]
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  trans ∏ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2),
      sahEdgeFactor lam (Nat.card (G.neighborSet p.1)) (Nat.card (G.neighborSet p.2))
  · refine (Finset.prod_bij (fun p _ ↦ s(.inl p.1, .inr p.2)) ?_ ?_ ?_ ?_).symm
    · intro p hp
      simp only [mem_edgeFinset]
      exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · intro e he
      induction e with | h x y =>
      have hxy : G.bipartiteDoubleCover.Adj x y := by
        have hmem : ∀ (inst : Fintype G.bipartiteDoubleCover.edgeSet) (e : Sym2 (V ⊕ V)),
            e ∈ @SimpleGraph.edgeFinset (V ⊕ V) G.bipartiteDoubleCover inst →
              e ∈ G.bipartiteDoubleCover.edgeSet := fun inst e h ↦
          (@Set.mem_toFinset _ G.bipartiteDoubleCover.edgeSet inst e).mp h
        exact G.bipartiteDoubleCover.mem_edgeSet.mp (hmem _ s(x, y) he)
      rcases x with u | u <;> rcases y with v | v
      · exact False.elim hxy
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩, Sym2.eq_swap⟩
      · exact False.elim hxy
    · intro p _
      change sahEdgeFactor lam (Nat.card (G.neighborSet p.1)) (Nat.card (G.neighborSet p.2)) =
        sahEdgeFactor lam (Nat.card (G.bipartiteDoubleCover.neighborSet (.inl p.1)))
          (Nat.card (G.bipartiteDoubleCover.neighborSet (.inr p.2)))
      rw [hcardL p.1, hcardR p.2]
  let f : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)),
     fun _ _ ↦ sahEdgeFactor_comm _ _ _⟩
  have hmap2 : ∀ e ∈ G.edgeFinset,
      (Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) = e)).prod
        (fun p ↦ sahEdgeFactor lam (Nat.card (G.neighborSet p.1))
          (Nat.card (G.neighborSet p.2))) = f e * f e := fun e he ↦ by
    induction e with | h u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hne : (u, v) ≠ (v, u) := fun h ↦ G.ne_of_adj huv (congrArg Prod.fst h)
    have hset : Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2 ∧ s(p.1, p.2) = s(u, v)) =
        {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff, Prod.ext_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.prod_pair hne]
    dsimp only [f]
    change sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) *
        sahEdgeFactor lam (Nat.card (G.neighborSet v)) (Nat.card (G.neighborSet u)) =
      sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) *
        sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v))
    rw [sahEdgeFactor_comm (a := Nat.card (G.neighborSet v))]
  have hfib := (Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (V × V)).filter (fun p ↦ G.Adj p.1 p.2))
    (t := G.edgeFinset) (g := fun p : V × V ↦ s(p.1, p.2))
    (fun p hp ↦ G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2))
    (fun p : V × V ↦ sahEdgeFactor lam (Nat.card (G.neighborSet p.1))
      (Nat.card (G.neighborSet p.2)))).symm
  simp_rw [Finset.filter_filter] at hfib
  refine hfib.trans (Finset.prod_congr (by ext e; simp [SimpleGraph.mem_edgeFinset]) fun e he ↦ ?_)
  dsimp only [f] at hmap2
  exact hmap2 e (by simpa [SimpleGraph.mem_edgeFinset] using he)

/-- Unweighted Sah upper bound RHS $j(G) = 2^{\mathrm{iso}(G)} \prod_{uv \in E(G)}
i(K_{d_u, d_v})^{1/(d_u d_v)}$. -/
noncomputable def sahUpperWithIso [Fintype V] (G : SimpleGraph V) : ℝ :=
  (2 : ℝ) ^ isolatedCount G * sahUpperProd G 1

lemma sahUpperWithIso_def [Fintype V] (G : SimpleGraph V) :
    sahUpperWithIso G = (2 : ℝ) ^ isolatedCount G * sahUpperProd G 1 := by
  rfl

lemma sahUpperWithIso_pos [Fintype V] (G : SimpleGraph V) : 0 < sahUpperWithIso G := by
  rw [sahUpperWithIso_def]
  exact mul_pos (by positivity) (sahUpperProd_pos G zero_le_one)

lemma sahUpperWithIso_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    sahUpperWithIso G = sahUpperWithIso H := by
  rw [sahUpperWithIso_def, sahUpperWithIso_def, isolatedCount_congr_iso e,
    sahUpperProd_congr_iso e 1]

lemma sahUpperWithIso_bipartiteDoubleCover [Fintype V] (G : SimpleGraph V) :
    sahUpperWithIso G.bipartiteDoubleCover = sahUpperWithIso G ^ 2 := by
  rw [sahUpperWithIso_def, sahUpperWithIso_def, isolatedCount_bipartiteDoubleCover,
    sahUpperProd_bipartiteDoubleCover, mul_comm 2 (isolatedCount G), pow_mul, mul_pow]

lemma sahUpperProd_regular [Fintype V] {G : SimpleGraph V} [instLF : G.LocallyFinite] {d : ℕ}
    (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    sahUpperProd G 1 = ((2 : ℝ) ^ (d + 1) - 1) ^ ((Fintype.card V : ℝ) / (2 * (d : ℝ))) := by
  classical
  rw [sahUpperProd_eq_prod_degree G 1]
  have hconst : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ sahEdgeFactor 1 (G.degree u) (G.degree v),
        fun _ _ ↦ sahEdgeFactor_comm _ _ _⟩ e =
        ((2 : ℝ) ^ (d + 1) - 1) ^ (1 / ((d : ℝ) * (d : ℝ))) := fun e _ ↦ by
    induction e with | h u v =>
    change sahEdgeFactor 1 (G.degree u) (G.degree v) = _
    rw [hreg u, hreg v, sahEdgeFactor_one]
    have hpow : (2 : ℝ) ^ d + (2 : ℝ) ^ d - 1 = (2 : ℝ) ^ (d + 1) - 1 := by
      rw [pow_succ']; ring
    rw [hpow]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have hbase_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := one_le_pow₀ (by norm_num)
    linarith
  have hdeg_inst : ∀ (v : V) (f₁ f₂ : Fintype (G.neighborSet v)),
      @SimpleGraph.degree V G v f₁ = @SimpleGraph.degree V G v f₂ :=
    fun v f₁ f₂ ↦
      calc @SimpleGraph.degree V G v f₁
          = @Fintype.card _ f₁ := (@SimpleGraph.card_neighborSet_eq_degree V G v f₁).symm
        _ = Nat.card (G.neighborSet v) := (@Nat.card_eq_fintype_card _ f₁).symm
        _ = @Fintype.card _ f₂ := @Nat.card_eq_fintype_card _ f₂
        _ = @SimpleGraph.degree V G v f₂ := @SimpleGraph.card_neighborSet_eq_degree V G v f₂
  have h2E : 2 * G.edgeFinset.card = Fintype.card V * d := by
    have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
      have hs := sum_degrees_eq_twice_card_edges (G := G)
      convert hs using 1
      refine Finset.sum_congr rfl fun v _ ↦ hdeg_inst v (instLF v) _
    have hregsum : ∑ v : V, G.degree v = Fintype.card V * d := by
      rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  rw [← Real.rpow_natCast _ G.edgeFinset.card, ← Real.rpow_mul hbase_nn]
  congr 1
  have h2E_real : (2 : ℝ) * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast h2E
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]
  nlinarith

end SahUpperFunctionals

/-! ### 2. Bigraph Edge Products and Lower-Bound Functionals -/

section BigraphAndLowerFunctionals

variable {V W : Type*}

/-- Symmetric bigraph edge factor for an edge `s(u, v)` with exactly one endpoint in `A`
(weight `lam`) and the other in `B` (weight `mu`). -/
noncomputable def bigraphPairFactor (A B : Set V) (lam mu : ℝ) (du dv : ℕ) (u v : V) : ℝ :=
  by
    classical
    exact if (u ∈ A ∧ v ∈ B) ∧ ¬ (v ∈ A ∧ u ∈ B) then
      ((1 + lam) ^ dv + (1 + mu) ^ du - 1) ^ (1 / ((du : ℝ) * (dv : ℝ)))
    else if (v ∈ A ∧ u ∈ B) ∧ ¬ (u ∈ A ∧ v ∈ B) then
      ((1 + lam) ^ du + (1 + mu) ^ dv - 1) ^ (1 / ((dv : ℝ) * (du : ℝ)))
    else 1

lemma bigraphPairFactor_def (A B : Set V) (lam mu : ℝ) (du dv : ℕ) (u v : V) :
    bigraphPairFactor A B lam mu du dv u v =
      (by
        classical
        exact if (u ∈ A ∧ v ∈ B) ∧ ¬ (v ∈ A ∧ u ∈ B) then
          ((1 + lam) ^ dv + (1 + mu) ^ du - 1) ^ (1 / ((du : ℝ) * (dv : ℝ)))
        else if (v ∈ A ∧ u ∈ B) ∧ ¬ (u ∈ A ∧ v ∈ B) then
          ((1 + lam) ^ du + (1 + mu) ^ dv - 1) ^ (1 / ((dv : ℝ) * (du : ℝ)))
        else 1) := by
  rfl

lemma bigraphPairFactor_symm (A B : Set V) (lam mu : ℝ) (du dv : ℕ) (u v : V) :
    bigraphPairFactor A B lam mu du dv u v =
      bigraphPairFactor A B lam mu dv du v u := by
  classical
  simp only [bigraphPairFactor_def]
  by_cases huv : u ∈ A ∧ v ∈ B <;> by_cases hvu : v ∈ A ∧ u ∈ B <;> simp [huv, hvu]

lemma bigraphPairFactor_pos (A B : Set V) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (du dv : ℕ) (u v : V) :
    0 < bigraphPairFactor A B lam mu du dv u v := by
  classical
  rw [bigraphPairFactor_def]
  have hl : 1 ≤ (1 + lam) ^ dv := one_le_pow₀ (by linarith)
  have hm : 1 ≤ (1 + mu) ^ du := one_le_pow₀ (by linarith)
  have hl' : 1 ≤ (1 + lam) ^ du := one_le_pow₀ (by linarith)
  have hm' : 1 ≤ (1 + mu) ^ dv := one_le_pow₀ (by linarith)
  split_ifs
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact zero_lt_one

/-- Biweighted bigraph edge product RHS $\prod_{uv \in E, u \in A, v \in B}
((1 + \lambda)^{d_v} + (1 + \mu)^{d_u} - 1)^{1/(d_u d_v)}$. -/
noncomputable def bigraphUpperProd [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (lam mu : ℝ) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ bigraphPairFactor A B lam mu
      (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) u v,
      fun u v ↦ bigraphPairFactor_symm A B lam mu _ _ u v⟩ e

lemma bigraphUpperProd_def [Fintype V] (G : SimpleGraph V) (A B : Set V) (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu =
      by
        classical
        exact ∏ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ bigraphPairFactor A B lam mu
            (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) u v,
            fun u v ↦ bigraphPairFactor_symm A B lam mu _ _ u v⟩ e := by
  rfl

lemma bigraphUpperProd_pos [Fintype V] (G : SimpleGraph V) (A B : Set V)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 < bigraphUpperProd G A B lam mu := by
  classical
  rw [bigraphUpperProd_def]
  refine Finset.prod_pos fun e _ ↦ ?_
  induction e with | h u v =>
  exact bigraphPairFactor_pos A B hlam hmu _ _ u v

@[simp]
lemma bigraphUpperProd_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (A B : Set V)
    (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu = 1 := by
  classical
  rw [bigraphUpperProd_def]
  have hemp : G.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e _
    induction e with | h u _ => exact isEmptyElim u
  rw [hemp, Finset.prod_empty]

lemma bigraphUpperProd_eq_prod_directed [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    {A B : Set V} (hbip : G.IsBipartiteWith A B) (lam mu : ℝ) :
    bigraphUpperProd G A B lam mu =
      by
        classical
        exact ∏ p ∈ (Finset.univ : Finset (V × V)).filter
            (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2),
          ((1 + lam) ^ G.degree p.2 + (1 + mu) ^ G.degree p.1 - 1) ^
            (1 / ((G.degree p.1 : ℝ) * (G.degree p.2 : ℝ))) := by
  classical
  rw [bigraphUpperProd_def]
  have hcard : ∀ v : V, Nat.card (G.neighborSet v) = G.degree v := fun v ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  refine (Finset.prod_bij (fun (p : V × V) _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact G.mem_edgeFinset.mpr hp.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Set.disjoint_left.mp hbip.disjoint hp₁.1 (h1 ▸ hp₂.2.1))
  · intro e he
    induction e with | h u v =>
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    rcases hbip.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hadj⟩, rfl⟩
    · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hu, hadj.symm⟩, Sym2.eq_swap⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hnot : ¬ (p.2 ∈ A ∧ p.1 ∈ B) := fun h ↦ Set.disjoint_left.mp hbip.disjoint hp.1 h.2
    change _ = bigraphPairFactor A B lam mu
      (Nat.card (G.neighborSet p.1)) (Nat.card (G.neighborSet p.2)) p.1 p.2
    rw [bigraphPairFactor_def, hcard p.1, hcard p.2]
    split_ifs with h1 h2 <;> first | rfl | exact False.elim (h1 ⟨⟨hp.1, hp.2.1⟩, hnot⟩)

lemma bigraphUpperProd_swap [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (lam mu : ℝ) :
    bigraphUpperProd G B A mu lam = bigraphUpperProd G A B lam mu := by
  classical
  let _ : G.LocallyFinite := inferInstance
  rw [bigraphUpperProd_eq_prod_directed hbip.symm mu lam,
    bigraphUpperProd_eq_prod_directed hbip lam mu]
  refine Finset.prod_bij (fun (p : V × V) _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩
  · rintro ⟨u, v⟩ _
    dsimp only
    rw [add_comm ((1 + mu) ^ G.degree v), mul_comm (G.degree u : ℝ)]

lemma bigraphUpperProd_same [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (lam : ℝ) :
    bigraphUpperProd G A B lam lam = sahUpperProd G lam := by
  classical
  rw [bigraphUpperProd_def, sahUpperProd_def]
  refine Finset.prod_congr (by ext e; simp) fun e he ↦ ?_
  induction e with | h u v =>
  have hadj : G.Adj u v := G.mem_edgeFinset.mp he
  change bigraphPairFactor A B lam lam
      (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v)) u v =
    sahEdgeFactor lam (Nat.card (G.neighborSet u)) (Nat.card (G.neighborSet v))
  rw [bigraphPairFactor_def, sahEdgeFactor_def]
  rcases hbip.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hnot : ¬ (v ∈ A ∧ u ∈ B) := fun h ↦ Set.disjoint_left.mp hbip.disjoint h.1 hv
    simp only [hu, hv, hnot, and_self, not_false_eq_true, ↓reduceIte]
    rw [add_comm ((1 + lam) ^ Nat.card (G.neighborSet v))]
  · have hnot2 : ¬ (u ∈ A ∧ v ∈ B) := fun h ↦ Set.disjoint_left.mp hbip.disjoint h.1 hu
    simp only [hv, hu, hnot2, and_self, not_false_eq_true, ↓reduceIte, false_and]
    rw [mul_comm (Nat.card (G.neighborSet v) : ℝ)]

/-- Complete bigraph bound functional including isolated vertices in both parts. -/
noncomputable def bigraphUpperWithIso [Fintype V] (G : SimpleGraph V) (A B : Set V)
    (lam mu : ℝ) : ℝ :=
  (1 + lam) ^ isolatedCountIn G A * (1 + mu) ^ isolatedCountIn G B * bigraphUpperProd G A B lam mu

lemma bigraphUpperWithIso_def [Fintype V] (G : SimpleGraph V) (A B : Set V) (lam mu : ℝ) :
    bigraphUpperWithIso G A B lam mu =
      (1 + lam) ^ isolatedCountIn G A * (1 + mu) ^ isolatedCountIn G B *
        bigraphUpperProd G A B lam mu := by
  rfl

lemma bigraphUpperWithIso_pos [Fintype V] (G : SimpleGraph V) (A B : Set V)
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    0 < bigraphUpperWithIso G A B lam mu := by
  rw [bigraphUpperWithIso_def]
  exact mul_pos (mul_pos (by positivity) (by positivity)) (bigraphUpperProd_pos G A B hlam hmu)

lemma bigraphUpperWithIso_swap [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (lam mu : ℝ) :
    bigraphUpperWithIso G B A mu lam = bigraphUpperWithIso G A B lam mu := by
  rw [bigraphUpperWithIso_def, bigraphUpperWithIso_def, bigraphUpperProd_swap hbip]
  ring

lemma bigraphUpperWithIso_same [Fintype V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) :
    bigraphUpperWithIso G A B 1 1 = sahUpperWithIso G := by
  rw [bigraphUpperWithIso_def, sahUpperWithIso_def, bigraphUpperProd_same hbip 1]
  have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
  rw [h1, ← pow_add, isolatedCountIn_add_isolatedCountIn G hbip.disjoint hcov]

lemma bigraphUpperProd_completeBipartiteGraph {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (lam mu : ℝ) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    bigraphUpperProd (completeBipartiteGraph (Fin a) (Fin b))
        (Set.range Sum.inl) (Set.range Sum.inr) lam mu =
      (1 + lam) ^ a + (1 + mu) ^ b - 1 := by
  classical
  let K := completeBipartiteGraph (Fin a) (Fin b)
  have hbip : K.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; simp at hj
    · rintro (i | j) (i' | j') hadj <;> simp [K] at hadj ⊢
  rw [bigraphUpperProd_eq_prod_directed hbip]
  let emb : (Fin a × Fin b) ↪ ((Fin a ⊕ Fin b) × (Fin a ⊕ Fin b)) :=
    ⟨fun q ↦ (Sum.inl q.1, Sum.inr q.2), fun q₁ q₂ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)⟩
  have hemb : ∀ q, emb q = (Sum.inl q.1, Sum.inr q.2) := fun _ ↦ rfl
  have hfilt : (Finset.univ : Finset ((Fin a ⊕ Fin b) × (Fin a ⊕ Fin b))).filter
      (fun p ↦ p.1 ∈ Set.range Sum.inl ∧ p.2 ∈ Set.range Sum.inr ∧ K.Adj p.1 p.2) =
      (Finset.univ : Finset (Fin a × Fin b)).map emb := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hemb]
    rcases x with i | j <;> rcases y with i' | j'
    · simp [K]
    · exact ⟨fun _ ↦ ⟨(i, j'), rfl⟩, fun _ ↦ ⟨⟨i, rfl⟩, ⟨j', rfl⟩, by simp [K]⟩⟩
    · simp [K]
    · simp [K]
  refine (Finset.prod_congr (Finset.ext fun p ↦ by
    have hp := Finset.ext_iff.mp hfilt p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp) (fun _ _ ↦ rfl)).trans ?_
  rw [Finset.prod_map]
  have hterm : ∀ q ∈ (Finset.univ : Finset (Fin a × Fin b)),
      ((1 + lam) ^ K.degree (emb q).2 + (1 + mu) ^ K.degree (emb q).1 - 1) ^
        (1 / ((K.degree (emb q).1 : ℝ) * (K.degree (emb q).2 : ℝ))) =
      ((1 + lam) ^ a + (1 + mu) ^ b - 1) ^ (1 / ((a : ℝ) * (b : ℝ))) := fun q _ ↦ by
    change ((1 + lam) ^ K.degree (Sum.inr q.2) + (1 + mu) ^ K.degree (Sum.inl q.1) - 1) ^
        (1 / ((K.degree (Sum.inl q.1) : ℝ) * (K.degree (Sum.inr q.2) : ℝ))) = _
    rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr, mul_comm (b : ℝ)]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  have hbase : 0 ≤ (1 + lam) ^ a + (1 + mu) ^ b - 1 := by
    have h1 : 1 ≤ (1 + lam) ^ a := one_le_pow₀ (by linarith)
    have h2 : 1 ≤ (1 + mu) ^ b := one_le_pow₀ (by linarith)
    linarith
  rw [← Real.rpow_natCast _ (a * b), ← Real.rpow_mul hbase]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hexp : (1 / ((a : ℝ) * (b : ℝ))) * ((a * b : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp [ha0, hb0]
  rw [hexp, Real.rpow_one]

lemma sahUpperProd_completeBipartiteGraph {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    sahUpperProd (completeBipartiteGraph (Fin a) (Fin b)) lam =
      (1 + lam) ^ a + (1 + lam) ^ b - 1 := by
  have hbip : (completeBipartiteGraph (Fin a) (Fin b)).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; simp at hj
    · rintro (i | j) (i' | j') hadj <;> simp at hadj ⊢
  rw [← bigraphUpperProd_same hbip lam]
  exact bigraphUpperProd_completeBipartiteGraph ha hb lam lam hlam hlam

/-- Lower bound RHS $\prod_{v \in V(G)} ((d_v + 1)\lambda + 1)^{1/(d_v + 1)}$. -/
noncomputable def sahLowerProd [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∏ v : V, (((Nat.card (G.neighborSet v) : ℝ) + 1) * lam + 1) ^
    (1 / ((Nat.card (G.neighborSet v) : ℝ) + 1))

lemma sahLowerProd_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    sahLowerProd G lam =
      ∏ v : V, (((Nat.card (G.neighborSet v) : ℝ) + 1) * lam + 1) ^
        (1 / ((Nat.card (G.neighborSet v) : ℝ) + 1)) := by
  rfl

lemma sahLowerProd_eq_prod_degree [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (lam : ℝ) :
    sahLowerProd G lam =
      ∏ v : V, (((G.degree v : ℝ) + 1) * lam + 1) ^ (1 / ((G.degree v : ℝ) + 1)) := by
  rw [sahLowerProd_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

lemma sahLowerProd_pos [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < sahLowerProd G lam := by
  rw [sahLowerProd_def]
  refine Finset.prod_pos fun v _ ↦ Real.rpow_pos_of_pos ?_ _
  positivity

@[simp]
lemma sahLowerProd_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) (lam : ℝ) :
    sahLowerProd G lam = 1 := by
  rw [sahLowerProd_def, Finset.univ_eq_empty, Finset.prod_empty]

lemma sahLowerProd_congr_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (lam : ℝ) :
    sahLowerProd G lam = sahLowerProd H lam := by
  rw [sahLowerProd_def, sahLowerProd_def]
  refine Fintype.prod_equiv e.toEquiv _ _ fun v ↦ ?_
  have hcard : Nat.card (G.neighborSet v) = Nat.card (H.neighborSet (e v)) :=
    Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨e y, e.map_adj_iff.mpr hy⟩
        invFun := fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.map_adj_iff.mp (by simpa using hz)⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }
  simp only [RelIso.coe_fn_toEquiv, hcard]

lemma sahLowerProd_top [Fintype V] [Nonempty V] {lam : ℝ} (hlam : 0 ≤ lam) :
    sahLowerProd (⊤ : SimpleGraph V) lam = (Fintype.card V : ℝ) * lam + 1 := by
  classical
  rw [sahLowerProd_eq_prod_degree]
  have hdeg : ∀ v : V, (((⊤ : SimpleGraph V).degree v : ℝ) + 1) = (Fintype.card V : ℝ) := fun v ↦ by
    have hcard : (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
      rw [← card_neighborSet_eq_degree]
      have hc : Fintype.card ((⊤ : SimpleGraph V).neighborSet v) =
          Fintype.card {x : V // x ≠ v} := Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, ((mem_neighborSet (⊤ : SimpleGraph V) v x).mp hx).symm⟩
          invFun := fun ⟨y, hy⟩ ↦ ⟨y, (mem_neighborSet (⊤ : SimpleGraph V) v y).mpr hy.symm⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [hc, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [hcard, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  simp_rw [hdeg, Finset.prod_const, Finset.card_univ]
  have hbase : 0 ≤ (Fintype.card V : ℝ) * lam + 1 := by positivity
  rw [← Real.rpow_natCast _ (Fintype.card V), ← Real.rpow_mul hbase]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [one_div_mul_cancel hn, Real.rpow_one]

end BigraphAndLowerFunctionals

end Papers.arxiv_2405_18815
