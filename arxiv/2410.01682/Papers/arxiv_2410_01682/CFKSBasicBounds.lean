module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01682.TwoCutExcess

/-!
# CFKS Basic Surplus Lower Bounds (`\label{lemma:m/n}` and `\label{lemma:surplus>n}`)

This module formalizes the basic Conlon–Fox–Kwan–Sudakov surplus lower bounds cited in
Section 2.1 (*Basics of cuts*, lines 238–247) of Eero Räty and István Tomon,
*Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under standard Lean axioms on
`MultiHypergraph V E`:

1. `exists_const_surplus_ge_card_edges_div_card_verts`:
   for every `r ≥ 2` and `2 ≤ k ≤ r`, `c * (#H.edges : ℝ) ≤ (#H.verts : ℝ) * H.surplus r k`.
2. `exists_const_surplus_ge_card_verts_of_no_isolated`:
   for every `r ≥ 2` and `2 ≤ k ≤ r`, every `r`-uniform `H` with `H.nonIsolatedVerts = H.verts`
   satisfies `c * (#H.verts : ℝ) ≤ H.surplus r k`.

## Main declarations

- `Papers.arxiv_2410_01682.exists_const_surplus_ge_card_edges_div_card_verts`
- `Papers.arxiv_2410_01682.exists_const_surplus_ge_card_verts_of_no_isolated`

## Source correspondence

- `main.tex`, Section 2.1 (lines 238–247):
  - `\label{lemma:m/n}`: `exists_const_surplus_ge_card_edges_div_card_verts`.
  - `\label{lemma:surplus>n}`: `exists_const_surplus_ge_card_verts_of_no_isolated`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_01682

section CFKSBasicBounds

private abbrev extColK {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (hk : 0 < k) (b : H.verts → Fin k) (v : V) : Fin k :=
  if hv : v ∈ H.verts then b ⟨v, hv⟩ else ⟨0, hk⟩

private abbrev poolVerts {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (hk : 0 < k) (b : H.verts → Fin k) : Finset V :=
  H.verts.filter fun v ↦ (extColK H hk b v).1 < 2

private abbrev poolPred {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (hk : 0 < k) (b : H.verts → Fin k) (e : E) : Prop :=
  2 ≤ #(H.inc e ∩ poolVerts H hk b) ∧ ∀ j : Fin k, 2 ≤ j.1 → ∃ v ∈ H.inc e, extColK H hk b v = j

private def poolGraph {V E : Type*} [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    {k : ℕ} (hk : 0 < k) (b : H.verts → Fin k) : MultiHypergraph V E where
  verts := H.verts
  edges := H.edges.filter (poolPred H hk b)
  inc e := if e ∈ H.edges.filter (poolPred H hk b) then H.inc e ∩ poolVerts H hk b else ∅
  inc_subset_verts _ he := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact Finset.inter_subset_right.trans (Finset.filter_subset _ _)
  inc_eq_empty_of_notMem _ he := ite_eq_right_iff.mpr fun h ↦ absurd h he

private lemma poolGraph_inc_bounds {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {r k : ℕ} (hk : 0 < k) (hH : H.IsUniform r) (b : H.verts → Fin k) :
    ∀ e ∈ (poolGraph H hk b).edges,
      2 ≤ #((poolGraph H hk b).inc e) ∧ #((poolGraph H hk b).inc e) ≤ r := fun e he ↦ by
  have he' : e ∈ H.edges.filter (poolPred H hk b) := he
  obtain ⟨heH, h2, _⟩ := Finset.mem_filter.mp he'
  rw [show (poolGraph H hk b).inc e = H.inc e ∩ poolVerts H hk b from
    ite_eq_left_iff.mpr fun h ↦ absurd he' h]
  exact ⟨h2, (Finset.card_le_card Finset.inter_subset_left).trans_eq (hH e heH)⟩

private def mergeColK {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) {k : ℕ}
    (hk2 : 2 ≤ k) (b : H.verts → Fin k) (c₂ : V → Fin 2) (v : V) : Fin k :=
  if (extColK H (by omega) b v).1 < 2 then ⟨(c₂ v).1, by have := (c₂ v).2; omega⟩
  else extColK H (by omega) b v

private lemma kCutEdges_poolGraph_eq {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) {k : ℕ} (hk2 : 2 ≤ k) (b : H.verts → Fin k) (c₂ : V → Fin 2) :
    (poolGraph H (by omega) b).kCutEdges 2 c₂ = H.kCutEdges k (mergeColK H hk2 b c₂) := by
  let hk : 0 < k := by omega
  ext e; simp only [MultiHypergraph.mem_kCutEdges_iff]
  refine ⟨fun ⟨he, hcut2⟩ ↦ ?_, fun ⟨heH, hcutk⟩ ↦ ?_⟩
  · have he' : e ∈ H.edges.filter (poolPred H hk b) := he
    obtain ⟨heH, _, hhigh⟩ := Finset.mem_filter.mp he'
    have hinc : (poolGraph H hk b).inc e = H.inc e ∩ poolVerts H hk b :=
      ite_eq_left_iff.mpr fun h ↦ absurd he' h
    refine ⟨heH, fun j ↦ ?_⟩
    by_cases hj : j.1 < 2
    · obtain ⟨v, hv, hcv⟩ := hcut2 ⟨j.1, hj⟩; rw [hinc, Finset.mem_inter] at hv
      have hlt : (extColK H hk b v).1 < 2 := (Finset.mem_filter.mp hv.2).2
      exact ⟨v, hv.1, by simp [mergeColK, hlt, congrArg Fin.val hcv]⟩
    · obtain ⟨v, hv, hbv⟩ := hhigh j (by omega)
      have hnlt : ¬ (extColK H hk b v).1 < 2 := by rw [hbv]; omega
      exact ⟨v, hv, by dsimp only [mergeColK]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt, hbv]⟩
  · have hlow : ∀ i : Fin 2, ∃ v ∈ H.inc e ∩ poolVerts H hk b, c₂ v = i := fun i ↦ by
      obtain ⟨v, hv, hmv⟩ := hcutk ⟨i.1, by have := i.2; omega⟩
      have hlt : (extColK H hk b v).1 < 2 := by_contra fun hnlt ↦ by
        simp only [mergeColK, hnlt, ↓reduceIte, Fin.ext_iff] at hmv; have := i.2; omega
      simp only [mergeColK, hlt, ↓reduceIte, Fin.ext_iff] at hmv
      exact ⟨v, Finset.mem_inter.mpr ⟨hv,
        Finset.mem_filter.mpr ⟨H.inc_subset_verts heH hv, hlt⟩⟩, Fin.ext hmv⟩
    obtain ⟨v₀, hv₀, hc₀⟩ := hlow 0; obtain ⟨v₁, hv₁, hc₁⟩ := hlow 1
    have hv01 : v₀ ≠ v₁ := fun hEq ↦ (by decide : (0 : Fin 2) ≠ 1) (hc₀.symm.trans (hEq ▸ hc₁))
    have hcard2 : 2 ≤ #(H.inc e ∩ poolVerts H hk b) :=
      (Finset.card_pair hv01).symm.trans_le (Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hv₀, Finset.singleton_subset_iff.mpr hv₁⟩))
    have hhigh : ∀ j : Fin k, 2 ≤ j.1 → ∃ v ∈ H.inc e, extColK H hk b v = j := fun j hj ↦ by
      obtain ⟨v, hv, hmv⟩ := hcutk j
      have hnlt : ¬ (extColK H hk b v).1 < 2 := fun hlt ↦ by
        simp only [mergeColK, hlt, ↓reduceIte, Fin.ext_iff] at hmv; have := (c₂ v).2; omega
      simp only [mergeColK, hnlt, ↓reduceIte] at hmv; exact ⟨v, hv, hmv⟩
    have heP : e ∈ (poolGraph H hk b).edges := Finset.mem_filter.mpr ⟨heH, hcard2, hhigh⟩
    exact ⟨heP, fun i ↦ by
      rw [show (poolGraph H hk b).inc e = H.inc e ∩ poolVerts H hk b from
        ite_eq_left_iff.mpr fun h ↦ absurd heP h]
      exact hlow i⟩

private lemma sum_pool_excess_le_surplus {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {r k : ℕ} (hk2 : 2 ≤ k) (hH : H.IsUniform r) :
    ∑ b : H.verts → Fin k, twoCutExcess (poolGraph H (by omega) b) ≤
      (k : ℝ) ^ #H.verts * H.surplus r k := by
  let hk : 0 < k := by omega
  have hmax_le : ∀ b : H.verts → Fin k, (poolGraph H hk b).maxKCut 2 ≤ H.maxKCut k := fun b ↦ by
    obtain ⟨c₂, hc₂⟩ := (poolGraph H hk b).exists_kCutCard_eq_maxKCut (k := 2) (by decide)
    rw [← hc₂, MultiHypergraph.kCutCard_def, kCutEdges_poolGraph_eq H hk2 b c₂,
      ← MultiHypergraph.kCutCard_def]
    exact H.kCutCard_le_maxKCut k (mergeColK H hk2 b c₂)
  let swapB (b : H.verts → Fin k) (ω : H.verts → Fin 2) (u : H.verts) : Fin k :=
    if (b u).1 < 2 then ⟨(ω u).1, by have := (ω u).2; omega⟩ else b u
  let swapW (b : H.verts → Fin k) (ω : H.verts → Fin 2) (u : H.verts) : Fin 2 :=
    if h : (b u).1 < 2 then ⟨(b u).1, h⟩ else ω u
  have hcard_eq : ∀ (b : H.verts → Fin k) (ω : H.verts → Fin 2),
      (poolGraph H hk b).kCutCard 2 (extCol2 (poolGraph H hk b) ω) =
        H.kCutCard k (extColK H hk (swapB b ω)) := fun b ω ↦ by
    rw [MultiHypergraph.kCutCard_def, kCutEdges_poolGraph_eq H hk2 b,
      ← MultiHypergraph.kCutCard_def]
    refine H.kCutCard_congr_on_verts fun v hv ↦ ?_
    have hvP : v ∈ (poolGraph H hk b).verts := hv
    have hcol : extCol2 (poolGraph H hk b) ω v = ω ⟨v, hv⟩ :=
      extCol2_of_mem (G := poolGraph H hk b) ω hvP
    refine Fin.ext ?_
    dsimp only [mergeColK, extColK, swapB]; simp only [hv, ↓reduceDIte]
    by_cases hlt : (b ⟨v, hv⟩).1 < 2 <;> simp [hlt, hcol]
  let ψ : (H.verts → Fin k) × (H.verts → Fin 2) → (H.verts → Fin k) × (H.verts → Fin 2) :=
    fun p ↦ (swapB p.1 p.2, swapW p.1 p.2)
  have hψ_inv : ∀ p, ψ (ψ p) = p := fun ⟨b, ω⟩ ↦ Prod.ext
    (funext fun u ↦ by
      dsimp only [ψ, swapB, swapW]; by_cases hlt : (b u).1 < 2 <;> simp [hlt, (ω u).2])
    (funext fun u ↦ by
      dsimp only [ψ, swapB, swapW]; by_cases hlt : (b u).1 < 2 <;> simp [hlt, (ω u).2])
  have hdbl : (∑ b : H.verts → Fin k, ∑ ω : H.verts → Fin 2,
        (H.kCutCard k (extColK H hk (swapB b ω)) : ℝ)) =
      (2 : ℝ) ^ #H.verts * ∑ b : H.verts → Fin k, (H.kCutCard k (extColK H hk b) : ℝ) := by
    rw [← Fintype.sum_prod_type (f := fun p : (H.verts → Fin k) × (H.verts → Fin 2) ↦
        (H.kCutCard k (extColK H hk (swapB p.1 p.2)) : ℝ)),
      show (∑ p : (H.verts → Fin k) × (H.verts → Fin 2),
          (H.kCutCard k (extColK H hk (swapB p.1 p.2)) : ℝ)) =
        ∑ q : (H.verts → Fin k) × (H.verts → Fin 2), (H.kCutCard k (extColK H hk q.1) : ℝ) from
        Finset.sum_bij (fun p _ ↦ ψ p) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ _ p₂ _ h ↦ by have := congrArg ψ h; rwa [hψ_inv, hψ_inv] at this)
          (fun q _ ↦ ⟨ψ q, Finset.mem_univ _, hψ_inv q⟩) (fun _ _ ↦ rfl),
      Fintype.sum_prod_type (f := fun q : (H.verts → Fin k) × (H.verts → Fin 2) ↦
        (H.kCutCard k (extColK H hk q.1) : ℝ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change ∑ _ : H.verts → Fin 2, (H.kCutCard k (extColK H hk b) : ℝ) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_avg : ∑ b : H.verts → Fin k,
      (∑ ω : (poolGraph H hk b).verts → Fin 2,
        ((poolGraph H hk b).kCutCard 2 (extCol2 (poolGraph H hk b) ω) : ℝ)) /
          (2 : ℝ) ^ #(poolGraph H hk b).verts =
      (k : ℝ) ^ #H.verts *
        (((Nat.stirlingSecond r k : ℝ) * (k.factorial : ℝ) / (k : ℝ) ^ r) * (#H.edges : ℝ)) := by
    change ∑ b : H.verts → Fin k, (∑ ω : H.verts → Fin 2,
      ((poolGraph H hk b).kCutCard 2 (extCol2 (poolGraph H hk b) ω) : ℝ)) / (2 : ℝ) ^ #H.verts = _
    rw [← Finset.sum_div]; simp_rw [hcard_eq]
    rw [hdbl, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ #H.verts ≠ 0)]
    exact ((div_eq_iff (by positivity : (k : ℝ) ^ #H.verts ≠ 0)).mp
      (MultiHypergraph.avg_kCutCard_eq (H := H) hH hk)).trans (mul_comm _ _)
  have hsum_max : ∑ b : H.verts → Fin k, ((poolGraph H hk b).maxKCut 2 : ℝ) ≤
      (k : ℝ) ^ #H.verts * (H.maxKCut k : ℝ) :=
    (Finset.sum_le_sum fun b _ ↦ Nat.cast_le.mpr (hmax_le b)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow])
  simp_rw [twoCutExcess_def]
  rw [Finset.sum_sub_distrib, hsum_avg, MultiHypergraph.surplus_def]; linarith

private lemma card_fun_eq_on_subset' {α β : Type*} [DecidableEq α] [Fintype α] [DecidableEq β]
    [Fintype β] (S : Finset α) (g : α → β) :
    #{f : α → β | ∀ x ∈ S, f x = g x} = (Fintype.card β) ^ (Fintype.card α - #S) := by
  have heq : (Finset.univ.filter fun f : α → β ↦ ∀ x ∈ S, f x = g x) =
      Fintype.piFinset fun x ↦ if x ∈ S then {g x} else Finset.univ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    exact forall_congr' fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
  rw [heq, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Finset.card_singleton, Finset.card_univ, Finset.prod_ite,
    Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_not,
    show (Finset.univ.filter fun x : α ↦ x ∈ S) = S by ext x; simp,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

private lemma card_poolGraph_hit_ge {V E : Type*} [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {r k : ℕ} (hr : 2 ≤ r) (hk2 : 2 ≤ k) (hkr : k ≤ r)
    (hH : H.IsUniform r) {e : E} (he : e ∈ H.edges) {v₀ : V} (hv₀ : v₀ ∈ H.inc e) :
    k ^ (#H.verts - r) ≤ #{b : H.verts → Fin k |
      e ∈ (poolGraph H (by omega) b).edges ∧ v₀ ∈ (poolGraph H (by omega) b).nonIsolatedVerts} := by
  let hk : 0 < k := by omega
  have h0r : 0 < r := by omega
  let S : Finset H.verts := Finset.univ.filter fun u ↦ u.1 ∈ H.inc e
  have hScard : #S = r := (card_verts_subtype_filter H (H.inc_subset_verts he)).trans (hH e he)
  have hv₀V : v₀ ∈ H.verts := H.inc_subset_verts he hv₀
  let u₀ : H.verts := ⟨v₀, hv₀V⟩
  have hu₀S : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
  let φ₀ : S ≃ Fin r := S.equivFin.trans (finCongr hScard)
  let φ : S ≃ Fin r := φ₀.trans (Equiv.swap (φ₀ ⟨u₀, hu₀S⟩) ⟨0, h0r⟩)
  have hφ₀ : φ ⟨u₀, hu₀S⟩ = ⟨0, h0r⟩ := by simp [φ]
  let g : H.verts → Fin k := fun u ↦
    if hu : u ∈ S then (if hlt : (φ ⟨u, hu⟩).1 < k then ⟨(φ ⟨u, hu⟩).1, hlt⟩ else ⟨0, hk⟩)
    else ⟨0, hk⟩
  have hb_of_lt : ∀ (b : H.verts → Fin k), (∀ u ∈ S, b u = g u) →
      ∀ (s : S) (hj : (φ s).1 < k), b s.1 = ⟨(φ s).1, hj⟩ := fun b hbg s hj ↦ by
    rw [hbg s.1 s.2]
    have hj' : (φ ⟨s.1, s.2⟩).1 < k := by simpa only [Subtype.eta] using hj
    simp only [g, s.2, ↓reduceDIte, hj']
  have hsub : (Finset.univ.filter fun b : H.verts → Fin k ↦ ∀ u ∈ S, b u = g u) ⊆
      Finset.univ.filter fun b : H.verts → Fin k ↦
        e ∈ (poolGraph H hk b).edges ∧ v₀ ∈ (poolGraph H hk b).nonIsolatedVerts := fun b hb ↦ by
    have hbg : ∀ u ∈ S, b u = g u := (Finset.mem_filter.mp hb).2
    have hbu₀ : b ⟨v₀, hv₀V⟩ = ⟨0, hk⟩ :=
      (hb_of_lt b hbg ⟨u₀, hu₀S⟩ (by rw [hφ₀]; exact hk)).trans (Fin.ext (by simp [hφ₀]))
    have hv₀_pool : v₀ ∈ H.inc e ∩ poolVerts H hk b := Finset.mem_inter.mpr ⟨hv₀,
      Finset.mem_filter.mpr ⟨hv₀V, by simp [extColK, hv₀V, hbu₀]⟩⟩
    let s₁ : S := φ.symm ⟨1, by omega⟩
    have hφ₁ : φ s₁ = ⟨1, by omega⟩ := φ.apply_symm_apply _
    have hbs₁ : b s₁.1 = ⟨1, by omega⟩ :=
      (hb_of_lt b hbg s₁ (by rw [hφ₁]; exact hk2)).trans (Fin.ext (by simp [hφ₁]))
    have hne01 : v₀ ≠ s₁.1.1 := fun hEq ↦ Nat.zero_ne_one
      (congrArg Fin.val (hbu₀.symm.trans ((congrArg b (Subtype.ext hEq)).trans hbs₁)))
    have hcard2 : 2 ≤ #(H.inc e ∩ poolVerts H hk b) :=
      (Finset.card_pair hne01).symm.trans_le (Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hv₀_pool, Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp s₁.2).2,
            Finset.mem_filter.mpr ⟨s₁.1.2, by simp [extColK, s₁.1.2, hbs₁]⟩⟩)⟩))
    have hhigh : ∀ j : Fin k, 2 ≤ j.1 → ∃ v ∈ H.inc e, extColK H hk b v = j := fun j _ ↦ by
      let sj : S := φ.symm ⟨j.1, lt_of_lt_of_le j.2 hkr⟩
      have hφj : φ sj = ⟨j.1, lt_of_lt_of_le j.2 hkr⟩ := φ.apply_symm_apply _
      have hbsj : b sj.1 = j :=
        (hb_of_lt b hbg sj (by rw [hφj]; exact j.2)).trans (Fin.ext (by simp [hφj]))
      exact ⟨sj.1.1, (Finset.mem_filter.mp sj.2).2, by simp [extColK, sj.1.2, hbsj]⟩
    have heP : e ∈ (poolGraph H hk b).edges := Finset.mem_filter.mpr ⟨he, hcard2, hhigh⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP,
      MultiHypergraph.mem_nonIsolatedVerts_iff.mpr ⟨e, heP, by
        rw [show (poolGraph H hk b).inc e = H.inc e ∩ poolVerts H hk b from
          ite_eq_left_iff.mpr fun h ↦ absurd heP h]
        exact hv₀_pool⟩⟩
  exact (by simpa [Fintype.card_fin, Fintype.card_coe, hScard] using
    card_fun_eq_on_subset' S g : _ = k ^ (#H.verts - r)).symm.trans_le (Finset.card_le_card hsub)

private lemma sum_card_ge_of_fiber_bound {V E β : Type*} [DecidableEq V] [DecidableEq β]
    {H : MultiHypergraph V E} {r k : ℕ} (hk : 0 < k) (hrn : r ≤ #H.verts)
    (T : Finset β) (F : (H.verts → Fin k) → Finset β) (hsub : ∀ b, F b ⊆ T)
    (hhit : ∀ x ∈ T, k ^ (#H.verts - r) ≤ #{b : H.verts → Fin k | x ∈ F b}) :
    ((k : ℝ) ^ #H.verts / (k : ℝ) ^ r) * (#T : ℝ) ≤ ∑ b : H.verts → Fin k, (#(F b) : ℝ) := by
  have hnat : k ^ (#H.verts - r) * #T ≤ ∑ b : H.verts → Fin k, #(F b) := by
    have hexp : ∀ b : H.verts → Fin k, #(F b) = ∑ x ∈ T, if x ∈ F b then 1 else 0 := fun b ↦ by
      rw [← Finset.inter_eq_right.mpr (hsub b), ← Finset.filter_mem_eq_inter, Finset.card_filter]
      exact Finset.sum_congr rfl fun x hx ↦ by simp only [Finset.mem_filter, hx, true_and]
    simp_rw [hexp]; rw [Finset.sum_comm]
    exact (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
      k ^ (#H.verts - r) * #T = ∑ _ ∈ T, k ^ (#H.verts - r)).trans_le
      ((Finset.sum_le_sum hhit).trans_eq (Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _))
  rw [show (k : ℝ) ^ #H.verts = (k : ℝ) ^ (#H.verts - r) * (k : ℝ) ^ r by
      rw [← pow_add, Nat.sub_add_cancel hrn],
    mul_div_cancel_right₀ _ (pow_ne_zero r (Nat.cast_ne_zero.mpr hk.ne'))]
  exact_mod_cast hnat

/-- For every `r ≥ 2` and `2 ≤ k ≤ r`, there exists a constant `c > 0` depending only on `(r, k)`
such that every `r`-uniform multi-hypergraph `H` satisfies
`c * (#H.edges : ℝ) ≤ (#H.verts : ℝ) * H.surplus r k`. -/
theorem exists_const_surplus_ge_card_edges_div_card_verts {r k : ℕ} (hr : 2 ≤ r)
    (hk2 : 2 ≤ k) (hkr : k ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform r →
      c * (#H.edges : ℝ) ≤ (#H.verts : ℝ) * H.surplus r k := by
  refine ⟨(2 : ℝ) / ((2 : ℝ) ^ r * (k : ℝ) ^ r), by positivity, fun {V E} H hH ↦ ?_⟩
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq E := Classical.decEq E
  have hk : 0 < k := by omega
  by_cases hEdges : #H.edges = 0
  · rw [hEdges, Nat.cast_zero, mul_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (MultiHypergraph.surplus_nonneg hH hk)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hEdges)
  have hr_le_n : r ≤ #H.verts := by
    rw [← hH e₀ he₀]; exact Finset.card_le_card (H.inc_subset_verts he₀)
  have hsum_edges := sum_card_ge_of_fiber_bound (H := H) hk hr_le_n H.edges
    (fun b ↦ (poolGraph H hk b).edges) (fun _ ↦ Finset.filter_subset _ _) fun e he ↦ by
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hH e he]; omega)
      exact (card_poolGraph_hit_ge hr hk2 hkr hH he hv₀).trans (Finset.card_le_card fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩)
  have hsum_b : ∑ b : H.verts → Fin k, ((2 : ℝ) / (2 : ℝ) ^ r * (#(poolGraph H hk b).edges : ℝ)) ≤
      ∑ b : H.verts → Fin k, (#H.verts : ℝ) * twoCutExcess (poolGraph H hk b) :=
    Finset.sum_le_sum fun b _ ↦ twoCutExcess_ge_edges_div_verts (poolGraph_inc_bounds hk hH b)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_b
  have h1 := mul_le_mul_of_nonneg_left hsum_edges (by positivity : (0 : ℝ) ≤ (2 : ℝ) / (2 : ℝ) ^ r)
  have h2 :=
    mul_le_mul_of_nonneg_left (sum_pool_excess_le_surplus hk2 hH) (Nat.cast_nonneg #H.verts)
  have halg : ((2 : ℝ) / (2 : ℝ) ^ r) * (((k : ℝ) ^ #H.verts / (k : ℝ) ^ r) * (#H.edges : ℝ)) =
      (k : ℝ) ^ #H.verts * (((2 : ℝ) / ((2 : ℝ) ^ r * (k : ℝ) ^ r)) * (#H.edges : ℝ)) := by ring
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (k : ℝ) ^ #H.verts)

/-- Explicit-constant form of `\label{lemma:surplus>n}` (`(1 / (r * 2 ^ r * k ^ r)) * #H.verts ≤
H.surplus r k`). -/
theorem surplus_ge_card_verts_of_no_isolated_explicit {r k : ℕ} (hr : 2 ≤ r)
    (hk2 : 2 ≤ k) (hkr : k ≤ r) {V E : Type*} (H : MultiHypergraph V E) (hH : H.IsUniform r)
    (hNI : H.nonIsolatedVerts = H.verts) :
    ((1 : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r * (k : ℝ) ^ r)) * (#H.verts : ℝ) ≤ H.surplus r k := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq E := Classical.decEq E
  have hk : 0 < k := by omega
  by_cases hVerts : #H.verts = 0
  · rw [hVerts, Nat.cast_zero, mul_zero]; exact MultiHypergraph.surplus_nonneg hH hk
  obtain ⟨v_init, hv_init⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hVerts)
  obtain ⟨e₀, he₀, _⟩ := MultiHypergraph.mem_nonIsolatedVerts_iff.mp (hNI ▸ hv_init)
  have hr_le_n : r ≤ #H.verts := by
    rw [← hH e₀ he₀]; exact Finset.card_le_card (H.inc_subset_verts he₀)
  have hsum_ni := sum_card_ge_of_fiber_bound (H := H) hk hr_le_n H.verts
    (fun b ↦ (poolGraph H hk b).nonIsolatedVerts)
    (fun b ↦ (poolGraph H hk b).nonIsolatedVerts_subset_verts) fun v hv ↦ by
      obtain ⟨e, he, hve⟩ := MultiHypergraph.mem_nonIsolatedVerts_iff.mp (hNI ▸ hv)
      exact (card_poolGraph_hit_ge hr hk2 hkr hH he hve).trans (Finset.card_le_card fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
  have hsum_b : ∑ b : H.verts → Fin k,
        ((1 : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r)) * (#(poolGraph H hk b).nonIsolatedVerts : ℝ) ≤
      ∑ b : H.verts → Fin k, twoCutExcess (poolGraph H hk b) :=
    Finset.sum_le_sum fun b _ ↦ twoCutExcess_ge_nonIsolatedVerts hr (poolGraph_inc_bounds hk hH b)
  rw [← Finset.mul_sum] at hsum_b
  have h1 := mul_le_mul_of_nonneg_left hsum_ni (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) * 2 ^ r))
  have h2 := sum_pool_excess_le_surplus hk2 hH
  have halg : ((1 : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r)) *
        (((k : ℝ) ^ #H.verts / (k : ℝ) ^ r) * (#H.verts : ℝ)) =
      (k : ℝ) ^ #H.verts * (((1 : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r * (k : ℝ) ^ r)) * (#H.verts : ℝ)) :=
    by ring
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (k : ℝ) ^ #H.verts)

/-- For every `r ≥ 2` and `2 ≤ k ≤ r`, there exists a constant `c > 0` depending only on `(r, k)`
such that every `r`-uniform multi-hypergraph `H` without isolated vertices
(`H.nonIsolatedVerts = H.verts`) satisfies `c * (#H.verts : ℝ) ≤ H.surplus r k`. -/
theorem exists_const_surplus_ge_card_verts_of_no_isolated {r k : ℕ} (hr : 2 ≤ r)
    (hk2 : 2 ≤ k) (hkr : k ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform r →
      H.nonIsolatedVerts = H.verts → c * (#H.verts : ℝ) ≤ H.surplus r k :=
  ⟨1 / ((r : ℝ) * 2 ^ r * k ^ r), by positivity, fun H hH hNI ↦
    surplus_ge_card_verts_of_no_isolated_explicit hr hk2 hkr H hH hNI⟩

end CFKSBasicBounds

end Papers.arxiv_2410_01682
