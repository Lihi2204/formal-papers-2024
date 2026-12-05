module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Jacob Fox, Benjamin Gunby,
   Xiaoyu He, Dhruv Mubayi, Andrew Suk, Jacques Verstraëte, "On Off-Diagonal Hypergraph Ramsey
   Numbers", arXiv:2404.02021, https://arxiv.org/abs/2404.02021, DOI:
   https://doi.org/10.1093/imrn/rnaf122. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02021.Avoidability
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Pair-Coloring Tables and the Erdős–Hajnal Lower Bound

Formalizes `IsGoodPairTable`, `no_red_copy_of_isGoodPairTable`, Lemma 2.4
(`exists_isGoodPairTable`), and Theorem 1.2 (`ramsey3_Knnn_ge_of_one_third_lt_mpair`) from
`arXiv:2404.02021`, using standard Lean axioms.
-/

namespace Papers.arxiv_2404_02021
open TauCeti.UniformHypergraph Finset
public section

/-! ## Section 1: Pair-Table Properties and Red Avoidance -/

/-- A pair-coloring table `g : Fin t → Fin t → Fin t → Bool` is good for `(M, ε)` if its red
triples form an oriented $3$-graph, every nonempty `S` with `#S ≤ M` has `2 * #{red in S³} < #S`,
and every three subsets of size at least `t ^ (1 - ε)` span a red triple. -/
def IsGoodPairTable {t : ℕ} (M : ℕ) (ε : ℝ) (g : Fin t → Fin t → Fin t → Bool) : Prop :=
  (∃ G : OrientedThreeGraph (Fin t), ∀ a b c : Fin t, g a b c = false ↔ (a, b, c) ∈ G.edges) ∧
  (∀ S : Finset (Fin t), S.Nonempty → #S ≤ M →
    2 * #((S ×ˢ S ×ˢ S).filter fun x ↦ g x.1 x.2.1 x.2.2 = false) < #S) ∧
  (∀ X Y Z : Finset (Fin t), (t : ℝ) ^ (1 - ε) ≤ (#X : ℝ) → (t : ℝ) ^ (1 - ε) ≤ (#Y : ℝ) →
    (t : ℝ) ^ (1 - ε) ≤ (#Z : ℝ) → ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, g x y z = false)

/-- Definitional characterization of `IsGoodPairTable`. -/
lemma isGoodPairTable_iff {t M : ℕ} {ε : ℝ} {g : Fin t → Fin t → Fin t → Bool} :
    IsGoodPairTable M ε g ↔
      (∃ G : OrientedThreeGraph (Fin t), ∀ a b c : Fin t, g a b c = false ↔ (a, b, c) ∈ G.edges) ∧
      (∀ S : Finset (Fin t), S.Nonempty → #S ≤ M →
        2 * #((S ×ˢ S ×ˢ S).filter fun x ↦ g x.1 x.2.1 x.2.2 = false) < #S) ∧
      (∀ X Y Z : Finset (Fin t), (t : ℝ) ^ (1 - ε) ≤ (#X : ℝ) → (t : ℝ) ^ (1 - ε) ≤ (#Y : ℝ) →
        (t : ℝ) ^ (1 - ε) ≤ (#Z : ℝ) → ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z, g x y z = false) := Iff.rfl

private lemma emb_triple {α : Type*} [LinearOrder α] {a b c : α} (hab : a < b) (hbc : b < c)
    (hc : #({a, b, c} : Finset α) = 3) :
    let q := ({a, b, c} : Finset α).orderEmbOfFin hc; q 0 = a ∧ q 1 = b ∧ q 2 = c := by
  intro q; have hm (x) (hx : x ∈ ({a, b, c} : Finset α)) : x ∈ Set.range q :=
    (range_orderEmbOfFin _ hc).symm ▸ mem_coe.mpr hx
  obtain ⟨i₀, h0⟩ := hm a (by simp); obtain ⟨i₁, h1⟩ := hm b (by simp)
  obtain ⟨i₂, h2⟩ := hm c (by simp); have := q.lt_iff_lt.mp (h0.trans_lt (h1 ▸ hab))
  have := q.lt_iff_lt.mp (h1.trans_lt (h2 ▸ hbc)); exact ⟨(Fin.ext (by omega) : i₀ = 0) ▸ h0,
    (Fin.ext (by omega) : i₁ = 1) ▸ h1, (Fin.ext (by omega) : i₂ = 2) ▸ h2⟩

private lemma pairCol_lt {N t : ℕ} (f : Finset (Fin N) → Fin t) (g : Fin t → Fin t → Fin t → Bool)
    {x y z : Fin N} (hxy : x < y) (hyz : y < z) :
    pairColoring N t f g {x, y, z} = g (f {x, y}) (f {y, z}) (f {z, x}) := by
  have hc : #({x, y, z} : Finset (Fin N)) = 3 := by simp [hxy.ne, hyz.ne, (hxy.trans hyz).ne]
  obtain ⟨h0, h1, h2⟩ := emb_triple hxy hyz hc; simp [pairColoring_def, hc, h0, h1, h2]

/-- If `H` is avoidable and `g` is a good pair table for `#H.shadow`, then `pairColoring N t f g`
has no red copy of `H`. -/
theorem no_red_copy_of_isGoodPairTable {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} (hH : IsAvoidable H) {N t : ℕ} {ε : ℝ}
    {g : Fin t → Fin t → Fin t → Bool} (hg : IsGoodPairTable (#H.shadow) ε g)
    (f : Finset (Fin N) → Fin t) :
    ¬ H.Embeds ((Kn3 N).colorClass (pairColoring N t f g) false) := by
  classical
  rintro hEmb; rcases embeds_iff.mp hEmb with ⟨φ, hφ⟩; rw [isEmbed_iff, isHom_iff] at hφ
  obtain ⟨⟨G, hG⟩, hGirth, _⟩ := isGoodPairTable_iff.mp hg; let lo := LinearOrder.lift' φ hφ.1
  let f' (A : Finset V) := f (A.image φ); let S := H.shadow.image f'
  let G' : OrientedThreeGraph (Fin t) :=
    { edges := G.edges.filter fun p ↦ p.1 ∈ S ∧ p.2.1 ∈ S ∧ p.2.2 ∈ S
      distinct_coords := fun _ hp ↦ G.distinct_coords _ (mem_filter.mp hp).1
      no_other_perm := fun a b c hp ↦ let h := G.no_other_perm a b c (mem_filter.mp hp).1
        ⟨fun q ↦ h.1 (mem_filter.mp q).1, fun q ↦ h.2.1 (mem_filter.mp q).1,
         fun q ↦ h.2.2.1 (mem_filter.mp q).1, fun q ↦ h.2.2.2.1 (mem_filter.mp q).1,
         fun q ↦ h.2.2.2.2 (mem_filter.mp q).1⟩ }
  have hPair : @IsPairHom V (Fin t) lo _ H G' f' := (@isPairHom_iff V (Fin t) lo _ H G' f').mpr
    fun u v w huv hvw he ↦ by
      have hc := (mem_edges_colorClass_iff.mp
        (by simpa only [image_insert, image_singleton] using hφ.2 _ he)).2
      rw [pairCol_lt f g huv hvw] at hc
      have hsh {x y : V} (hxy : x ≠ y) (hx : x ∈ ({u, v, w} : Finset V))
          (hy : y ∈ ({u, v, w} : Finset V)) : f' {x, y} ∈ S := mem_image_of_mem f' <|
        (mem_shadow_iff (by omega)).mpr ⟨card_pair hxy, _, he, fun _ hz ↦
          (mem_insert.mp hz).elim (· ▸ hx) (fun h ↦ mem_singleton.mp h ▸ hy)⟩
      exact mem_filter.mpr ⟨(hG _ _ _).mp
        (by simpa only [f', image_insert, image_singleton] using hc),
        hsh huv.ne (by simp) (by simp), hsh hvw.ne (by simp) (by simp),
        hsh (huv.trans hvw).ne.symm (by simp) (by simp)⟩
  rcases hasBergeCycle_iff.mp ((isAvoidable_iff.mp hH) lo t G' f' hPair) with
    ⟨m, hm, v, e, hvInj, heInj, heMem, hinc⟩
  let S₀ := univ.biUnion e
  let nxt (i : Fin m) : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hS₀sub : S₀ ⊆ S := fun _ hx ↦ by
    rcases mem_biUnion.mp hx with ⟨i, _, hxi⟩
    obtain ⟨_, hpG', hpEq⟩ := OrientedThreeGraph.mem_toUniformHypergraph_edges.mp (heMem i)
    obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp hpG'; rw [← hpEq] at hxi
    simp only [mem_insert, mem_singleton] at hxi; rcases hxi with rfl | rfl | rfl <;> assumption
  have hrest (i : Fin m) : #(e i \ {v i, v (nxt i)}) = 1 := by
    have hne : i ≠ nxt i := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [nxt] at hv; by_cases hi : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi] at hv; omega
      · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega
    rw [card_sdiff_of_subset (fun _ hx ↦ (mem_insert.mp hx).elim (· ▸ (hinc i).1)
      (fun h ↦ mem_singleton.mp h ▸ (hinc i).2)), G'.toUniformHypergraph.edge_card _ (heMem i),
      card_pair (hvInj.ne hne)]
  have hS₀card : #S₀ ≤ 2 * m := by
    refine (card_le_card (t := univ.image v ∪ univ.biUnion fun i ↦ e i \ {v i, v (nxt i)})
      fun x hx ↦ ?_).trans ((card_union_le _ _).trans ((add_le_add (card_image_le.trans_eq
        (card_fin m)) card_biUnion_le).trans_eq (by simp [hrest, two_mul])))
    rcases mem_biUnion.mp hx with ⟨i, _, hxi⟩
    by_cases hxv : x ∈ univ.image v; · exact mem_union_left _ hxv
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨hxi, fun h ↦ by
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl <;> exact hxv (by simp)⟩⟩)
  have hex (i : Fin m) := OrientedThreeGraph.mem_toUniformHypergraph_edges.mp (heMem i)
  have hm_le : m ≤ #((S₀ ×ˢ S₀ ×ˢ S₀).filter fun x ↦ g x.1 x.2.1 x.2.2 = false) := by
    rw [← card_fin m]; refine card_le_card_of_injOn (fun i ↦ (hex i).choose) (fun i _ ↦ ?_)
      (fun i _ j _ h ↦ by
        dsimp only at h; exact heInj (by rw [← (hex i).choose_spec.2, h, (hex j).choose_spec.2]))
    have hm₀ := (hex i).choose_spec.2.symm ▸ subset_biUnion_of_mem e (mem_univ i)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hm₀ (by simp), mem_product.mpr
      ⟨hm₀ (by simp), hm₀ (by simp)⟩⟩, (hG _ _ _).mpr (mem_filter.mp (hex i).choose_spec.1).1⟩)
  have := hGirth S₀ ⟨v ⟨0, by omega⟩, mem_biUnion.mpr ⟨⟨0, by omega⟩, mem_univ _,
    (hinc ⟨0, by omega⟩).1⟩⟩ ((card_le_card hS₀sub).trans (card_image_le (f := f'))); omega

/-! ## Section 2: Probabilistic Alteration Construction of Good Pair Tables -/

open Real (rpow_natCast rpow_mul rpow_add rpow_le_rpow rpow_le_rpow_of_exponent_le
  rpow_le_one_of_one_le_of_nonpos rpow_nonneg rpow_pos_of_pos rpow_one mul_rpow exp exp_log
  exp_nat_mul exp_add exp_le_exp exp_zero add_one_le_exp log log_le_rpow_div log_nonneg)
open Fintype (card_prod card_fun card_coe card_subtype_compl card_le_of_injective)
private abbrev DT (n : ℕ) :=
  {e : Fin n × Fin n × Fin n // e.1 ≠ e.2.1 ∧ e.2.1 ≠ e.2.2 ∧ e.1 ≠ e.2.2}
private abbrev Ω2 (t : ℕ) := DT (2 * t) → Bool
private def bw {E : Type*} [Fintype E] (p : ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p else 1 - p
private lemma bw_nonneg {E : Type*} [Fintype E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : E → Bool) : 0 ≤ bw p ω := prod_nonneg fun e _ ↦ by
  cases ω e <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
private lemma sum_bw_eq_one {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) :
    ∑ ω : E → Bool, bw p ω = 1 :=
  (Fintype.prod_sum fun (_ : E) (b : Bool) ↦ if b then p else 1 - p).symm.trans <| by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel, prod_const_one]
private lemma sum_bw_fixed {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) (S : Finset E)
    (v : Bool) : ∑ ω : E → Bool with (∀ e ∈ S, ω e = v), bw p ω =
      (if v then p else 1 - p) ^ #S := by
  let g (e : E) (b : Bool) : ℝ := if e ∈ S ∧ b ≠ v then 0 else if b then p else 1 - p
  rw [show ∑ ω : E → Bool with (∀ e ∈ S, ω e = v), bw p ω = ∑ ω : E → Bool, ∏ e, g e (ω e) from by
    rw [sum_filter]; refine sum_congr rfl fun ω _ ↦ ?_; split_ifs with hω
    · exact prod_congr rfl fun e _ ↦ by
        simp [g, show ¬(e ∈ S ∧ ω e ≠ v) from fun ⟨h, n⟩ ↦ n (hω e h)]
    · push Not at hω; rcases hω with ⟨e₀, he₀, hne₀⟩
      exact (prod_eq_zero (mem_univ e₀) (by simp [g, he₀, hne₀])).symm, ← Fintype.prod_sum]
  simp_rw [show ∀ e : E, ∑ b : Bool, g e b = if e ∈ S then (if v then p else 1 - p) else 1 from
    fun e ↦ by rw [Fintype.sum_bool]; by_cases he : e ∈ S <;> cases v <;> simp [g, he]]
  simp [prod_const]
private lemma sum_bw_mul_card_filter {E α : Type*} [Fintype E] [DecidableEq E] (p : ℝ)
    (𝒜 : Finset α) (cond : α → (E → Bool) → Prop) [∀ a, DecidablePred (cond a)] :
    ∑ ω : E → Bool, bw p ω * (#(𝒜.filter fun a ↦ cond a ω) : ℝ) =
      ∑ a ∈ 𝒜, ∑ ω : E → Bool with cond a ω, bw p ω := by
  simp_rw [card_filter, Nat.cast_sum, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ by
    rw [sum_filter]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
private lemma sum_biUnion_le_of_nonneg' {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s has ih =>
    rw [biUnion_insert, sum_insert has]; linarith [sum_union_inter (s₁ := t a)
      (s₂ := s.biUnion t) (f := f), sum_nonneg fun b (_ : b ∈ t a ∩ s.biUnion t) ↦ hf b]
private abbrev badP (n : ℕ) : Finset (DT n × DT n) := univ.filter fun q ↦ q.1 ≠ q.2 ∧
  ({q.1.1.1, q.1.1.2.1, q.1.1.2.2} : Finset (Fin n)) = {q.2.1.1, q.2.1.2.1, q.2.1.2.2}
private abbrev badGL (n k : ℕ) := ((univ : Finset (Fin n)).powersetCard k).biUnion fun S ↦
  (((univ : Finset (DT n)).filter fun e ↦ e.1.1 ∈ S ∧ e.1.2.1 ∈ S ∧
    e.1.2.2 ∈ S).powersetCard ((k + 1) / 2)).image (S, ·)
private abbrev badG (n M : ℕ) := (Icc 4 M).biUnion (badGL n)
private abbrev badB (n m₃ : ℕ) := ((univ : Finset (Fin n)).powersetCard m₃) ×ˢ
  ((univ : Finset (Fin n)).powersetCard m₃) ×ˢ ((univ : Finset (Fin n)).powersetCard m₃)
private abbrev tris3 {n : ℕ} (q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
  (univ : Finset (DT n)).filter fun e ↦ e.1.1 ∈ q.1 ∧ e.1.2.1 ∈ q.2.1 ∧ e.1.2.2 ∈ q.2.2

private lemma badP_lt {t : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (ht : 650 ≤ t) :
    ∑ ω : Ω2 t, bw ((t : ℝ) ^ (-2 + δ)) ω *
      (#((badP (2 * t)).filter fun q ↦ ω q.1 = true ∧ ω q.2 = true) : ℝ) < t / 3 := by
  rw [sum_bw_mul_card_filter]; let p : ℝ := (t : ℝ) ^ (-2 + δ)
  have hterm : ∀ q ∈ badP (2 * t), ∑ ω : Ω2 t with (ω q.1 = true ∧ ω q.2 = true), bw p ω =
      p ^ 2 := fun q hq ↦ by
    rw [show (univ.filter fun ω : Ω2 t ↦ ω q.1 = true ∧ ω q.2 = true) = univ.filter fun ω ↦
      ∀ e ∈ ({q.1, q.2} : Finset (DT (2 * t))), ω e = true by ext ω; simp,
      sum_bw_fixed, card_pair (mem_filter.mp hq).2.1]; rfl
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
  let S (a : _ × _ × _) : Finset (Fin (2 * t)) := {a.1, a.2.1, a.2.2}
  have hcard : #(badP (2 * t)) ≤ 216 * t ^ 3 := by
    rw [← card_image_of_injective _ fun _ _ h ↦
      Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)]
    refine (card_le_card (t := univ.biUnion fun a ↦ ((S a) ×ˢ (S a) ×ˢ (S a)).image (a, ·))
      fun ab hab ↦ ?_).trans ((card_biUnion_le_card_mul _ _ 27 fun a _ ↦ ?_).trans_eq
        (by rw [card_univ, card_prod, card_prod, Fintype.card_fin]; ring))
    · rcases mem_image.mp hab with ⟨q, hq, rfl⟩
      have hm : ∀ x ∈ ({q.2.1.1, q.2.1.2.1, q.2.1.2.2} : Finset (Fin (2 * t))), x ∈ S q.1.1 :=
        fun _ hx ↦ by dsimp [S]; exact (mem_filter.mp hq).2.2.symm ▸ hx
      exact mem_biUnion.mpr ⟨q.1.1, mem_univ _, mem_image.mpr ⟨q.2.1, mem_product.mpr
        ⟨hm _ (by simp), mem_product.mpr ⟨hm _ (by simp), hm _ (by simp)⟩⟩, rfl⟩⟩
    · have hs : #(S a) ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      exact card_image_le.trans (by
        rw [card_product, card_product]
        exact (Nat.mul_le_mul hs (Nat.mul_le_mul hs hs)).trans (by norm_num))
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (by omega); have htpos : (0 : ℝ) < t := by linarith
  calc (#(badP (2 * t)) : ℝ) * p ^ 2 ≤ (216 * (t : ℝ) ^ 3) * p ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 216 * (t : ℝ) ^ (-1 + 2 * δ) := by
        dsimp [p]; rw [← rpow_natCast (t : ℝ) 3, ← rpow_natCast ((t : ℝ) ^ (-2 + δ)) 2,
          ← rpow_mul htpos.le, mul_assoc, ← rpow_add htpos]; congr 2; push_cast; ring
    _ ≤ 216 := by linarith [rpow_le_one_of_one_le_of_nonpos ht1 (by linarith : -1 + 2 * δ ≤ 0)]
    _ < t / 3 := by linarith [show (650 : ℝ) ≤ t by exact_mod_cast ht]

private lemma badG_lt (M : ℕ) {t : ℕ} {δ : ℝ} (hδ_def : δ = 1 / (2 * (M : ℝ) + 4))
    (hC₂ : (3 * (∑ k ∈ Icc 4 M, (2 : ℝ) ^ k * (k : ℝ) ^ (3 * ((k + 1) / 2))) + 1) ^ 2 ≤ t)
    (ht1 : 1 ≤ t) : ∑ ω : Ω2 t, bw ((t : ℝ) ^ (-2 + δ)) ω *
      (#((badG (2 * t) M).filter fun q ↦ ∀ e ∈ q.2, ω e = true) : ℝ) < t / 3 := by
  rw [sum_bw_mul_card_filter]; let p : ℝ := (t : ℝ) ^ (-2 + δ)
  let W (F : Finset (DT (2 * t))) := ∑ ω : Ω2 t with (∀ e ∈ F, ω e = true), bw p ω
  have ht1R : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht1; have htpos : (0 : ℝ) < t := by linarith
  have hp1 : p ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht1R (by
    rw [hδ_def]; linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 1)
      (by linarith [show (0 : ℝ) ≤ M by positivity] : 1 ≤ 2 * (M : ℝ) + 4)])
  have hle_sum : ∑ q ∈ badG (2 * t) M, W q.2 ≤ ∑ k ∈ Icc 4 M, ∑ q ∈ badGL (2 * t) k, W q.2 :=
    sum_biUnion_le_of_nonneg' _ _ fun _ ↦ sum_nonneg fun ω _ ↦ bw_nonneg (by positivity) hp1 ω
  have hterm_k : ∀ k ∈ Icc 4 M, ∑ q ∈ badGL (2 * t) k, W q.2 ≤
      (2 : ℝ) ^ k * (k : ℝ) ^ (3 * ((k + 1) / 2)) * (t : ℝ) ^ (1 / 2 : ℝ) := fun k hk ↦ by
    have hkM := (mem_Icc.mp hk).2; let m := (k + 1) / 2
    have hq_wt : ∀ q ∈ badGL (2 * t) k, W q.2 = p ^ m := fun q hq ↦ by
      rcases mem_biUnion.mp hq with ⟨S, _, hqS⟩; rcases mem_image.mp hqS with ⟨F, hF, rfl⟩
      dsimp [W]; rw [sum_bw_fixed, (mem_powersetCard.mp hF).2]; rfl
    rw [sum_congr rfl hq_wt, sum_const, nsmul_eq_mul]
    have h𝒜₂k_card : #(badGL (2 * t) k) ≤ (2 * t) ^ k * k ^ (3 * m) := by
      refine card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ k ^ (3 * m)) fun S hS ↦
        card_image_le.trans ?_).trans (by
          rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
          exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)))
      rw [card_powersetCard]; refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left
        ((card_le_card_of_injOn (fun e ↦ (e.1.1, e.1.2.1, e.1.2.2)) (t := S ×ˢ S ×ˢ S)
          (fun e he ↦ by
            obtain ⟨_, h1, h2, h3⟩ := mem_filter.mp (mem_coe.mp he)
            exact mem_coe.mpr (mem_product.mpr ⟨h1, mem_product.mpr ⟨h2, h3⟩⟩))
          (fun _ _ _ _ h ↦ Subtype.ext h)).trans_eq (by
            simp [card_product, (mem_powersetCard.mp hS).2]; ring)) m).trans_eq
        (pow_mul k 3 m).symm)
    have hexp : (k : ℝ) + (-2 + δ) * (m : ℝ) ≤ 1 / 2 := by
      have : (k : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : k ≤ 2 * m)
      have : δ * m ≤ 1 / 2 := by
        rw [hδ_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith [show (2 : ℝ) * m ≤ M + 1 by exact_mod_cast (by omega : 2 * m ≤ M + 1)]
      linarith
    calc (#(badGL (2 * t) k) : ℝ) * p ^ m ≤
          ((2 : ℝ) ^ k * (k : ℝ) ^ (3 * m) * (t : ℝ) ^ k) * p ^ m := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (h𝒜₂k_card.trans_eq (by rw [mul_pow]; ring))) (by positivity)
      _ = (2 : ℝ) ^ k * (k : ℝ) ^ (3 * m) * ((t : ℝ) ^ ((k : ℝ) + (-2 + δ) * m)) := by
          dsimp [p]; rw [← rpow_natCast (t : ℝ) k, ← rpow_natCast ((t : ℝ) ^ (-2 + δ)) m,
            ← rpow_mul htpos.le, mul_assoc, ← rpow_add htpos]
      _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ (3 * m) * (t : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ht1R hexp) (by positivity)
  set C₂ : ℝ := ∑ k ∈ Icc 4 M, (2 : ℝ) ^ k * (k : ℝ) ^ (3 * ((k + 1) / 2))
  have : ((t : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = t := by
    rw [← rpow_natCast, ← rpow_mul htpos.le, show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, rpow_one]
  have h1 : (3 * C₂ + 1) * (t : ℝ) ^ (1 / 2 : ℝ) ≤ t := (mul_le_mul_of_nonneg_right
    (by nlinarith [rpow_nonneg htpos.le (1 / 2 : ℝ)] : 3 * C₂ + 1 ≤ (t : ℝ) ^ (1 / 2 : ℝ))
    (rpow_nonneg htpos.le _)).trans_eq (by rw [← rpow_add htpos]; norm_num)
  change ∑ q ∈ badG (2 * t) M, W q.2 < t / 3
  linarith [rpow_pos_of_pos htpos (1 / 2 : ℝ),
    hle_sum.trans ((sum_le_sum hterm_k).trans_eq (by rw [← sum_mul]))]

private lemma tris3_ge {n m₃ : ℕ} (A B C : Finset (Fin n)) (hA : #A = m₃) (hB : #B = m₃)
    (hC : #C = m₃) : m₃ ^ 3 ≤ #(tris3 (A, B, C)) + 3 * m₃ ^ 2 := by
  let U := (A ×ˢ C).image (fun x ↦ (x.1, x.1, x.2)) ∪ ((A ×ˢ B).image (fun x ↦ (x.1, x.2, x.2)) ∪
    (A ×ˢ B).image (fun x ↦ (x.1, x.2, x.1)))
  have hsub : A ×ˢ B ×ˢ C ⊆ (tris3 (A, B, C)).image Subtype.val ∪ U := fun x hx ↦ by
    rcases mem_product.mp hx with ⟨h1, h23⟩; rcases mem_product.mp h23 with ⟨h2, h3⟩
    simp only [U, mem_union, mem_image, mem_product]
    by_cases h12 : x.1 = x.2.1
    · exact Or.inr (Or.inl ⟨(x.1, x.2.2), ⟨h1, h3⟩, Prod.ext rfl (Prod.ext h12 rfl)⟩)
    by_cases h23' : x.2.1 = x.2.2
    · exact Or.inr (Or.inr (Or.inl ⟨(x.1, x.2.1), ⟨h1, h2⟩, Prod.ext rfl (Prod.ext rfl h23')⟩))
    by_cases h13 : x.1 = x.2.2
    · exact Or.inr (Or.inr (Or.inr ⟨(x.1, x.2.1), ⟨h1, h2⟩, Prod.ext rfl (Prod.ext rfl h13)⟩))
    exact Or.inl ⟨⟨x, h12, h23', h13⟩, mem_filter.mpr ⟨mem_univ _, h1, h2, h3⟩, rfl⟩
  have hs {X Y : Finset (Fin n)} {g : Fin n × Fin n → Fin n × Fin n × Fin n} (a : #X = m₃)
      (b : #Y = m₃) : #((X ×ˢ Y).image g) ≤ m₃ ^ 2 :=
    card_image_le.trans_eq (by rw [card_product, a, b, ← sq])
  have h1 : #(A ×ˢ B ×ˢ C) = m₃ ^ 3 := by simp [card_product, hA, hB, hC]; ring
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_image_le (f := Subtype.val) (s := tris3 (A, B, C))
  have h3 : #U ≤ 3 * m₃ ^ 2 := ((card_union_le _ _).trans <| add_le_add (hs hA hC)
    ((card_union_le _ _).trans <| add_le_add (hs hA hB) (hs hA hB))).trans_eq (by ring)
  omega

private lemma badB_lt {t : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ) (hδ14 : δ ≤ 1 / 4) (h2ε : 2 * ε ≤ δ / 2)
    (hε0 : 0 < ε) (ht4 : 4 ≤ t) (hm₃_ge6 : (6 : ℝ) ≤ (t : ℝ) ^ (1 - ε))
    (hlog_t : (96 / δ) ≤ (t : ℝ) ^ (δ / 4)) : let m₃ := Nat.ceil ((t : ℝ) ^ (1 - ε))
    ∑ ω : Ω2 t, bw ((t : ℝ) ^ (-2 + δ)) ω *
      (#((badB (2 * t) m₃).filter fun q ↦ ∀ e ∈ tris3 q, ω e = false) : ℝ) < t / 3 := by
  intro m₃; rw [sum_bw_mul_card_filter]; let p : ℝ := (t : ℝ) ^ (-2 + δ)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have ht1R : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (by omega)
  have hp0 : 0 ≤ p := rpow_nonneg htpos.le _
  have hp1 : p ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht1R (by linarith)
  have hm₃_6 : 6 ≤ m₃ := by exact_mod_cast hm₃_ge6.trans (Nat.le_ceil _)
  have hterm : ∀ q ∈ badB (2 * t) m₃, ∑ ω : Ω2 t with (∀ e ∈ tris3 q, ω e = false),
      bw p ω ≤ exp (-(1 / 2 : ℝ) * (t : ℝ) ^ (1 - 3 * ε + δ)) := fun q hq ↦ by
    rcases q with ⟨A, B, C⟩
    simp only [mem_product, mem_powersetCard, subset_univ, true_and] at hq
    let k := #(tris3 (A, B, C)); have htri := tris3_ge A B C hq.1 hq.2.1 hq.2.2
    have h2 : (m₃ : ℝ) ^ 3 ≤ 2 * (k : ℝ) := by
      have : 6 * m₃ ^ 2 ≤ m₃ ^ 3 := (Nat.mul_le_mul_right _ hm₃_6).trans_eq (by ring)
      exact_mod_cast (by omega : m₃ ^ 3 ≤ 2 * k)
    have hpow : (t : ℝ) ^ (1 - 3 * ε + δ) = p * ((t : ℝ) ^ (1 - ε)) ^ (3 : ℕ) := by
      dsimp [p]; rw [← rpow_natCast, ← rpow_mul htpos.le, ← rpow_add htpos]; congr 1; ring
    have hp_mul : (1 / 2 : ℝ) * (t : ℝ) ^ (1 - 3 * ε + δ) ≤ p * (k : ℝ) := by
      have h3 := (pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((t : ℝ) ^ (1 - ε))) 3).trans h2
      nlinarith
    rw [sum_bw_fixed]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact ((pow_le_pow_left₀ (a := 1 - p) (by linarith) (by linarith [add_one_le_exp (-p)])
      k).trans_eq (exp_nat_mul (-p) k).symm).trans (exp_le_exp.mpr (by nlinarith))
  have h𝒜₃_card : (#(badB (2 * t) m₃) : ℝ) ≤ exp (3 * m₃ * log (2 * (t : ℝ))) := by
    have hP₃ : #((univ : Finset (Fin (2 * t))).powersetCard m₃) ≤ (2 * t) ^ m₃ := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_le_pow _ _
    have hN : #(badB (2 * t) m₃) ≤ (2 * t) ^ (3 * m₃) := by
      rw [card_product, card_product]
      exact (Nat.mul_le_mul hP₃ (Nat.mul_le_mul hP₃ hP₃)).trans_eq
        (by rw [← pow_add, ← pow_add]; congr 1; omega)
    exact (by exact_mod_cast hN : (#(badB (2 * t) m₃) : ℝ) ≤ (2 * (t : ℝ)) ^ (3 * m₃)).trans_eq
      (by
        conv_lhs => rw [← exp_log (by positivity : (0 : ℝ) < 2 * t), ← exp_nat_mul]
        congr 1; push_cast; ring)
  have hlog_bound : 3 * (m₃ : ℝ) * log (2 * (t : ℝ)) ≤ (1 / 2 : ℝ) * (t : ℝ) ^ (1 - 3 * ε + δ) := by
    let a := (t : ℝ) ^ (1 - ε); let b := (t : ℝ) ^ (δ / 4)
    have hm₃_lt : (m₃ : ℝ) ≤ 2 * a := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ a)]
    have h2p : (2 : ℝ) ^ (δ / 4) ≤ 2 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (rpow_one 2)
    have h1 := log_le_rpow_div (by positivity : 0 ≤ 2 * (t : ℝ)) (by positivity : 0 < δ / 4)
    rw [mul_rpow (by norm_num) htpos.le] at h1
    change log (2 * (t : ℝ)) ≤ (2 : ℝ) ^ (δ / 4) * b / (δ / 4) at h1
    have hlog0 : 0 ≤ log (2 * (t : ℝ)) := log_nonneg (by linarith)
    calc 3 * (m₃ : ℝ) * log (2 * (t : ℝ)) ≤ 6 * a * log (2 * (t : ℝ)) := by nlinarith
      _ ≤ 6 * a * (2 * b / (δ / 4)) := by gcongr; exact h1.trans (by gcongr)
      _ = (1 / 2 : ℝ) * a * ((96 / δ) * b) := by ring
      _ ≤ (1 / 2 : ℝ) * a * (b * b) := by gcongr
      _ = (1 / 2 : ℝ) * (t : ℝ) ^ (1 - ε + δ / 2) := by
          dsimp [a, b]; rw [← rpow_add htpos, mul_assoc, ← rpow_add htpos]; congr 2; ring
      _ ≤ (1 / 2 : ℝ) * (t : ℝ) ^ (1 - 3 * ε + δ) := mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le ht1R (by linarith)) (by positivity)
  calc ∑ q ∈ badB (2 * t) m₃, ∑ ω : Ω2 t with (∀ e ∈ tris3 q, ω e = false), bw p ω
      ≤ (#(badB (2 * t) m₃) : ℝ) * exp (-(1 / 2 : ℝ) * (t : ℝ) ^ (1 - 3 * ε + δ)) :=
        (sum_le_sum hterm).trans_eq (by rw [sum_const, nsmul_eq_mul])
    _ ≤ exp (3 * m₃ * log (2 * (t : ℝ)) - (1 / 2 : ℝ) * (t : ℝ) ^ (1 - 3 * ε + δ)) :=
        (mul_le_mul_of_nonneg_right h𝒜₃_card (by positivity)).trans_eq
          (by rw [← exp_add]; congr 1; ring)
    _ ≤ exp 0 := exp_le_exp.mpr (by linarith)
    _ < t / 3 := by rw [exp_zero]; linarith [show (4 : ℝ) ≤ t by exact_mod_cast ht4]

private def tbl {t : ℕ} (ι : Fin t → Fin (2 * t)) (ω : Ω2 t) (a b c : Fin t) : Bool :=
  if h : ι a ≠ ι b ∧ ι b ≠ ι c ∧ ι a ≠ ι c then !(ω ⟨(ι a, ι b, ι c), h⟩) else true
private lemma tbl_false {t : ℕ} (ι : Fin t → Fin (2 * t)) (ω : Ω2 t) {a b c : Fin t} :
    tbl ι ω a b c = false ↔
      ∃ h : ι a ≠ ι b ∧ ι b ≠ ι c ∧ ι a ≠ ι c, ω ⟨(ι a, ι b, ι c), h⟩ = true := by
  dsimp only [tbl]; split_ifs with h <;> simp [h]

private lemma tbl_good {M t : ℕ} {ε : ℝ} (ω : Ω2 t) (ι : Fin t → Fin (2 * t))
    (hιInj : Function.Injective ι)
    (hB1 : ∀ q ∈ badP (2 * t), ω q.1 = true → ω q.2 = true → ∀ i : Fin t, ι i ≠ q.1.1.1)
    (hB2 : ∀ q ∈ badG (2 * t) M, (∀ e ∈ q.2, ω e = true) → ∃ v ∈ q.1, ∀ i, ι i ≠ v)
    (hB3 : ∀ q ∈ badB (2 * t) (Nat.ceil ((t : ℝ) ^ (1 - ε))),
      (∀ e ∈ tris3 q, ω e = false) → ∃ v ∈ q.1, ∀ i, ι i ≠ v) :
    IsGoodPairTable M ε (tbl ι ω) := by
  classical
  have hinj3 : Function.Injective fun x : Fin t × Fin t × Fin t ↦ (ι x.1, ι x.2.1, ι x.2.2) :=
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h; simp [hιInj h.1, hιInj h.2.1, hιInj h.2.2]
  have hno_perm {a b c a' b' c' : Fin t} (hset : ({a, b, c} : Finset (Fin t)) = {a', b', c'})
      (hne : (a, b, c) ≠ (a', b', c')) (h1 : tbl ι ω a b c = false)
      (h2 : tbl ι ω a' b' c' = false) : False := by
    obtain ⟨hd1, h1'⟩ := (tbl_false ι ω).mp h1; obtain ⟨hd2, h2'⟩ := (tbl_false ι ω).mp h2
    exact hB1 (⟨_, hd1⟩, ⟨_, hd2⟩) (mem_filter.mpr ⟨mem_univ _, fun he ↦ hne (hinj3
      (congrArg Subtype.val he)), by
      simpa [image_insert, image_singleton] using congrArg (image ι) hset⟩) h1' h2' a rfl
  refine isGoodPairTable_iff.mpr ⟨⟨
    { edges := univ.filter fun p : Fin t × Fin t × Fin t ↦ tbl ι ω p.1 p.2.1 p.2.2 = false
      distinct_coords := fun _ hp ↦ let hd := ((tbl_false ι ω).mp (mem_filter.mp hp).2).1
        ⟨ne_of_apply_ne ι hd.1, ne_of_apply_ne ι hd.2.1, ne_of_apply_ne ι hd.2.2⟩
      no_other_perm := fun a b c hp ↦ by
        have hg0 := (mem_filter.mp hp).2; have hd := ((tbl_false ι ω).mp hg0).1
        have ha : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
          ⟨ne_of_apply_ne ι hd.1, ne_of_apply_ne ι hd.2.1, ne_of_apply_ne ι hd.2.2⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ hno_perm (by ext x; simp; tauto)
          (by simp [Prod.ext_iff]; tauto) hg0 (mem_filter.mp h).2 },
    fun a b c ↦ by simp⟩, ?_, ?_⟩
  · intro S hSne hSM
    let R := (S ×ˢ S ×ˢ S).filter fun x ↦ tbl ι ω x.1 x.2.1 x.2.2 = false
    change 2 * #R < #S
    have hd_of : ∀ x ∈ R, ι x.1 ≠ ι x.2.1 ∧ ι x.2.1 ≠ ι x.2.2 ∧ ι x.1 ≠ ι x.2.2 :=
      fun x hx ↦ ((tbl_false ι ω).mp (mem_filter.mp hx).2).1
    by_cases hS4 : 4 ≤ #S
    · by_contra hnot
      let fMap (x : R) : DT (2 * t) := ⟨(ι x.1.1, ι x.1.2.1, ι x.1.2.2), hd_of x.1 x.2⟩
      obtain ⟨F', hF'sub, hF'card⟩ := exists_subset_card_eq (show (#S + 1) / 2 ≤
        #(R.attach.image fMap) by rw [card_image_of_injective _ (fun _ _ h ↦ Subtype.ext
          (hinj3 (congrArg Subtype.val h))), card_attach]; omega)
      obtain ⟨_, hvS', hvNe⟩ := hB2 (S.image ι, F') (mem_biUnion.mpr ⟨#S, mem_Icc.mpr ⟨hS4, hSM⟩,
        mem_biUnion.mpr ⟨S.image ι, mem_powersetCard.mpr ⟨subset_univ _,
          card_image_of_injective S hιInj⟩, mem_image.mpr ⟨F', mem_powersetCard.mpr ⟨fun _ he ↦ by
            rcases mem_image.mp (hF'sub he) with ⟨⟨_, hxR⟩, _, rfl⟩
            rcases mem_product.mp (mem_filter.mp hxR).1 with ⟨hx1, hx23⟩
            rcases mem_product.mp hx23 with ⟨hx2, hx3⟩
            exact mem_filter.mpr ⟨mem_univ _, mem_image_of_mem ι hx1,
              mem_image_of_mem ι hx2, mem_image_of_mem ι hx3⟩, hF'card⟩, rfl⟩⟩⟩) fun _ he ↦ by
        rcases mem_image.mp (hF'sub he) with ⟨⟨_, hxR⟩, _, rfl⟩
        exact ((tbl_false ι ω).mp (mem_filter.mp hxR).2).2
      rcases mem_image.mp hvS' with ⟨s, _, rfl⟩; exact hvNe s rfl
    · have hmem_S : ∀ x ∈ R, ({x.1, x.2.1, x.2.2} : Finset (Fin t)) ⊆ S := fun _ hx _ hz ↦ by
        rcases mem_product.mp (mem_filter.mp hx).1 with ⟨h1, h23⟩
        rcases mem_product.mp h23 with ⟨h2, h3⟩; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hcard3 : ∀ x ∈ R, #{x.1, x.2.1, x.2.2} = 3 := fun x hx ↦ by
        obtain ⟨h12, h23, h13⟩ := hd_of x hx
        simp [card_insert_of_notMem, ne_of_apply_ne ι h12, ne_of_apply_ne ι h23,
          ne_of_apply_ne ι h13]
      by_cases hS3 : #S = 3
      · have hR_le1 : #R ≤ 1 := card_le_one.mpr fun x hx y hy ↦ by_contra fun hne ↦
          hno_perm ((eq_of_subset_of_card_le (hmem_S x hx) (by rw [hcard3 x hx, hS3])).trans
            (eq_of_subset_of_card_le (hmem_S y hy) (by rw [hcard3 y hy, hS3])).symm) hne
            (mem_filter.mp hx).2 (mem_filter.mp hy).2
        omega
      · have hRe : R = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          have : 3 ≤ #S := hcard3 x hx ▸ card_le_card (hmem_S x hx); omega
        have := hSne.card_pos; rw [hRe, card_empty]; omega
  · intro X Y Z hX hY hZ
    obtain ⟨X', hX'sub, hX'card⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hX)
    obtain ⟨Y', hY'sub, hY'card⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hY)
    obtain ⟨Z', hZ'sub, hZ'card⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hZ)
    by_contra hno; push Not at hno
    have hpw {A' : Finset (Fin t)} {k : ℕ} (hk : #A' = k) :
        A'.image ι ∈ (univ : Finset (Fin (2 * t))).powersetCard k :=
      mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injective _ hιInj).trans hk⟩
    obtain ⟨_, hvA, hvNe⟩ := hB3 (X'.image ι, Y'.image ι, Z'.image ι) (mem_product.mpr
      ⟨hpw hX'card, mem_product.mpr ⟨hpw hY'card, hpw hZ'card⟩⟩) fun e he ↦ by
      obtain ⟨_, he1, he2, he3⟩ := mem_filter.mp he; rcases mem_image.mp he1 with ⟨x, hx, hxEq⟩
      rcases mem_image.mp he2 with ⟨y, hy, hyEq⟩; rcases mem_image.mp he3 with ⟨z, hz, hzEq⟩
      have hne : ι x ≠ ι y ∧ ι y ≠ ι z ∧ ι x ≠ ι z := by simpa [hxEq, hyEq, hzEq] using e.2
      rw [show e = ⟨(ι x, ι y, ι z), hne⟩ from Subtype.ext (Prod.ext hxEq.symm (Prod.ext hyEq.symm
        hzEq.symm))]
      exact Bool.eq_false_iff.mpr fun h ↦
        hno x (hX'sub hx) y (hY'sub hy) z (hZ'sub hz) ((tbl_false ι ω).mpr ⟨hne, h⟩)
    rcases mem_image.mp hvA with ⟨x, _, rfl⟩; exact hvNe x rfl

/-- For every `M : ℕ`, there exists `ε₀ > 0` such that for all `0 < ε ≤ ε₀` and sufficiently
large `t`, there is a pair table `g` satisfying `IsGoodPairTable M ε g`. -/
theorem exists_isGoodPairTable (M : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ g : Fin t → Fin t → Fin t → Bool, IsGoodPairTable M ε g := by
  let δ : ℝ := 1 / (2 * (M : ℝ) + 4); have hδ0 : 0 < δ := by positivity
  have hδ14 : δ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [show (0 : ℝ) ≤ M by positivity]
  refine ⟨δ / 4, by positivity, fun ε hε0 hε ↦ ?_⟩
  have h2ε : 2 * ε ≤ δ / 2 := (by linarith); have h1ε_pos : 0 < 1 - ε := (by linarith)
  let C₂ : ℝ := ∑ k ∈ Icc 4 M, (2 : ℝ) ^ k * (k : ℝ) ^ (3 * ((k + 1) / 2))
  refine ⟨max 650 (max (Nat.ceil ((3 * C₂ + 1) ^ 2) + 1)
    (max (Nat.ceil ((6 : ℝ) ^ (1 / (1 - ε))) + 1) (Nat.ceil ((96 / δ) ^ (4 / δ)) + 1))),
    fun t ht ↦ ?_⟩
  have hrp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcb : c * b = 1) (hc : Nat.ceil (a ^ c) ≤ t) :
      a ≤ (t : ℝ) ^ b := ((by rw [← rpow_mul ha, hcb, rpow_one] : a = (a ^ c) ^ b).le).trans
    (rpow_le_rpow (by positivity) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hc)) hb)
  have ht_C₂ : (3 * C₂ + 1) ^ 2 ≤ t := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hm₃_ge6 : (6 : ℝ) ≤ (t : ℝ) ^ (1 - ε) :=
    hrp (by norm_num) h1ε_pos.le (div_mul_cancel₀ _ h1ε_pos.ne') (by omega)
  have hlog_t : 96 / δ ≤ (t : ℝ) ^ (δ / 4) := hrp (by positivity) (by positivity)
    (by field_simp : (4 / δ) * (δ / 4) = 1) (by omega)
  let m₃ := Nat.ceil ((t : ℝ) ^ (1 - ε)); let p : ℝ := (t : ℝ) ^ (-2 + δ)
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (by omega)
  have hp0 : 0 ≤ p := rpow_nonneg (by positivity) _
  have hp1 : p ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hE1 := badP_lt hδ0 hδ14 (by omega : 650 ≤ t); have hE2 := badG_lt M rfl ht_C₂ (by omega)
  have hE3 := badB_lt hδ0 hδ14 h2ε hε0 (by omega) hm₃_ge6 hlog_t
  let f₁ (ω : Ω2 t) := (badP (2 * t)).filter fun q ↦ ω q.1 = true ∧ ω q.2 = true
  let f₂ (ω : Ω2 t) := (badG (2 * t) M).filter fun q ↦ ∀ e ∈ q.2, ω e = true
  let f₃ (ω : Ω2 t) := (badB (2 * t) m₃).filter fun q ↦ ∀ e ∈ tris3 q, ω e = false
  let badCnt (ω : Ω2 t) := #(f₁ ω) + #(f₂ ω) + #(f₃ ω)
  have htot : ∑ ω : Ω2 t, bw p ω * (badCnt ω : ℝ) < t := by
    simp only [badCnt, f₁, f₂, f₃, Nat.cast_add, mul_add, sum_add_distrib]; linarith
  obtain ⟨ω, hω_lt⟩ : ∃ ω : Ω2 t, (badCnt ω : ℝ) < t := by
    by_contra h; push Not at h
    have hle : (t : ℝ) ≤ ∑ ω : Ω2 t, bw p ω * (badCnt ω : ℝ) := (by rw [← sum_mul,
      sum_bw_eq_one, one_mul] : (t : ℝ) = ∑ ω : Ω2 t, bw p ω * t).trans_le (sum_le_sum fun ω _ ↦
        mul_le_mul_of_nonneg_left (h ω) (bw_nonneg hp0 hp1 ω))
    linarith
  let delMin (S : Finset (Fin (2 * t))) : Fin (2 * t) :=
    if h : S.Nonempty then S.min' h else ⟨0, by omega⟩
  let B := (f₁ ω).image (·.1.1.1) ∪ (f₂ ω).image (delMin ·.1) ∪ (f₃ ω).image (delMin ·.1)
  have hB_lt : #B < t := ((card_union_le _ _).trans <| add_le_add ((card_union_le _ _).trans
    (add_le_add card_image_le card_image_le)) card_image_le).trans_lt (by exact_mod_cast hω_lt)
  obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq (show t ≤ #(univ \ B) by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]; omega)
  let ιEquiv : Fin t ≃ U := (Fintype.equivFinOfCardEq (by simp [hU_card])).symm
  let ι (i : Fin t) : Fin (2 * t) := (ιEquiv i).1
  have hιNotB : ∀ i : Fin t, ι i ∉ B := fun i ↦ (mem_sdiff.mp (hU_sub (ιEquiv i).2)).2
  refine ⟨tbl ι ω, tbl_good ω ι (fun i j hij ↦ ιEquiv.injective (Subtype.ext hij)) ?_ ?_ ?_⟩
  · exact fun q hq h1 h2 i hi ↦ hιNotB i (hi ▸ mem_union_left _ (mem_union_left _ (mem_image.mpr
      ⟨q, mem_filter.mpr ⟨hq, h1, h2⟩, rfl⟩)))
  · intro q hq hact
    have hqne : q.1.Nonempty := by
      rcases mem_biUnion.mp hq with ⟨k, hk, hq'⟩; rcases mem_biUnion.mp hq' with ⟨S, hS, hq''⟩
      rcases mem_image.mp hq'' with ⟨F, _, rfl⟩
      exact card_pos.mp (by rw [(mem_powersetCard.mp hS).2]; have := (mem_Icc.mp hk).1; omega)
    exact ⟨delMin q.1, by simp [delMin, hqne, min'_mem], fun i hi ↦ hιNotB i (hi ▸
      mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hact⟩, rfl⟩)))⟩
  · intro q hq hblue
    have hqne : q.1.Nonempty := card_pos.mp (by
      rcases mem_product.mp hq with ⟨hA, _⟩
      rw [(mem_powersetCard.mp hA).2]; exact Nat.ceil_pos.mpr (by positivity))
    exact ⟨delMin q.1, by simp [delMin, hqne, min'_mem], fun i hi ↦ hιNotB i (hi ▸
      mem_union_right _ (mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hblue⟩, rfl⟩))⟩

/-! ## Section 3: Theorem 1.2 (Erdős–Hajnal Lower Bound for `mpair H > 1 / 3`) -/

private lemma prefix_part {N k b m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmb : m ≤ b)
    (S : Fin k → Finset (Fin N)) (hdisj : ∀ r₁ r₂, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂))
    (hsize : ∀ r, b ≤ #(S r)) : ∃ (r₁ : Fin k) (x : Fin N) (I : Finset (Fin N)),
      I ⊆ S r₁ ∧ #I = m ∧ (∀ i ∈ I, i ≤ x) ∧
        ∀ r, r ≠ r₁ → b - (m - 1) ≤ #((S r).filter (x < ·)) := by
  have hNpos : 0 < N := Fin.pos (card_pos.mp (lt_of_lt_of_le (by omega) (hsize ⟨0, hk⟩))).choose
  let T := univ.filter fun x : Fin N ↦ ∃ r : Fin k, m ≤ #((S r).filter (· ≤ x))
  have hTne : T.Nonempty := ⟨⟨N - 1, Nat.sub_lt hNpos one_pos⟩, mem_filter.mpr ⟨mem_univ _,
    ⟨0, hk⟩, by
      rw [filter_true_of_mem fun z _ ↦ Fin.le_iff_val_le_val.mpr (by dsimp; have := z.isLt; omega)]
      exact hmb.trans (hsize ⟨0, hk⟩)⟩⟩
  let x := T.min' hTne; rcases (mem_filter.mp (T.min'_mem hTne)).2 with ⟨r₁, hr₁⟩
  obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq hr₁
  have hlt_of_not : ∀ r, x ∉ S r → #((S r).filter (· ≤ x)) < m := fun r hxr ↦ by
    by_cases hne : ((S r).filter (· ≤ x)).Nonempty
    · let y := ((S r).filter (· ≤ x)).max' hne; have hy := mem_filter.mp (max'_mem _ hne)
      have hyx : y < x := lt_of_le_of_ne hy.2 (fun h ↦ hxr (h ▸ hy.1))
      have hy_lt : #((S r).filter (· ≤ y)) < m := by_contra fun hge ↦
        hyx.not_ge (T.min'_le y (mem_filter.mpr ⟨mem_univ _, r, not_lt.mp hge⟩))
      exact (card_le_card fun z hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).1, le_max' _ z hz⟩).trans_lt
        hy_lt
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  refine ⟨r₁, x, I, hIsub.trans (filter_subset _ _), hIcard,
    fun _ hi ↦ (mem_filter.mp (hIsub hi)).2, fun r hr ↦ ?_⟩
  have hxp : x ∈ S r₁ := by_contra fun hnot ↦ (hlt_of_not r₁ hnot).not_ge hr₁
  have hr_lt := hlt_of_not r (disjoint_left.mp (hdisj r₁ r hr.symm) hxp)
  have hpart := card_filter_add_card_filter_not (s := S r) (p := (· ≤ x))
  rw [show (S r).filter (fun z ↦ ¬ z ≤ x) = (S r).filter (x < ·) by ext z; simp [not_le]] at hpart
  have := hsize r; omega

private lemma ord_tripartite {N n : ℕ} (hn : 3 ≤ n) {col : Finset (Fin N) → Bool}
    (hEmb : (Knnn n).Embeds ((Kn3 N).colorClass col true)) :
    ∃ I J K : Finset (Fin N), #I = n / 3 ∧ #J = n / 3 ∧ #K = n / 3 ∧
      (∀ i ∈ I, ∀ j ∈ J, i < j) ∧ (∀ j ∈ J, ∀ k ∈ K, j < k) ∧
      ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ K, col {i, j, k} = true := by
  classical
  rw [embeds_completeMultipartite_iff] at hEmb; rcases hEmb with ⟨φ, hφInj, hφEd⟩
  let S (i : Fin 3) : Finset (Fin N) := univ.image fun x : Fin (![n, n, n] i) ↦ φ ⟨i, x⟩
  have hSdisj : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → Disjoint (S r₁) (S r₂) := fun _ _ hne ↦
    disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩; rcases mem_image.mp h2 with ⟨_, _, hy⟩
      exact hne (congrArg Sigma.fst (hφInj hy)).symm
  have hScard : ∀ r : Fin 3, n ≤ #(S r) := fun r ↦ by
    rw [card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (hφInj h)).2),
      card_fin]; fin_cases r <;> simp
  let m := n / 3; have hm1 : 1 ≤ m := by omega
  obtain ⟨r₁, x₁, I, hIS, hIc, hIx, hrest1⟩ := prefix_part (by omega) hm1 (by omega) S hSdisj hScard
  let idx2 (u : Fin 2) : Fin 3 := if u.1 = 0 then r₁ + 1 else r₁ + 2
  let S' (u : Fin 2) := (S (idx2 u)).filter (x₁ < ·)
  obtain ⟨u, x₂, J, hJS', hJc, hJx, hrest2⟩ := prefix_part (by omega) hm1
    (by omega : m ≤ n - (m - 1)) S' (fun u₁ u₂ hu ↦ (hSdisj (idx2 u₁) (idx2 u₂) (by
      fin_cases r₁ <;> fin_cases u₁ <;> fin_cases u₂ <;> first | exact absurd rfl hu | decide)).mono
      (filter_subset _ _) (filter_subset _ _))
    fun u ↦ hrest1 (idx2 u) (by fin_cases r₁ <;> fin_cases u <;> decide)
  let v : Fin 2 := ⟨1 - u.1, by omega⟩
  have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp [v] at this; omega
  obtain ⟨K, hKS'', hKc⟩ := exists_subset_card_eq (show m ≤ #((S' v).filter (x₂ < ·)) by
    have := hrest2 v huv.symm; omega)
  refine ⟨I, J, K, hIc, hJc, hKc, fun i hi j hj ↦ (hIx i hi).trans_lt (mem_filter.mp (hJS' hj)).2,
    fun j hj k hk ↦ (hJx j hj).trans_lt (mem_filter.mp (hKS'' hk)).2, fun i hi j hj k hk ↦ ?_⟩
  rcases mem_image.mp (hIS hi) with ⟨xi, _, rfl⟩
  rcases mem_image.mp ((filter_subset _ _) (hJS' hj)) with ⟨xj, _, rfl⟩
  rcases mem_image.mp ((filter_subset _ _) ((filter_subset _ _) (hKS'' hk))) with ⟨xk, _, rfl⟩
  let E₃ : Finset (Fin N) := {φ ⟨r₁, xi⟩, φ ⟨idx2 u, xj⟩, φ ⟨idx2 v, xk⟩}
  have hex : ∀ r : Fin 3, ∃ g : Fin (![n, n, n] r), φ ⟨r, g⟩ ∈ E₃ := fun r ↦ by
    rcases (by decide : ∀ a : Fin 3, ∀ b : Fin 2, ∀ r : Fin 3, r = a ∨ r = (if b.1 = 0 then a + 1
      else a + 2) ∨ r = (if 1 - b.1 = 0 then a + 1 else a + 2)) r₁ u r with rfl | rfl | rfl <;>
      [exact ⟨xi, by simp [E₃]⟩; exact ⟨xj, by simp [E₃, idx2]⟩; exact ⟨xk, by simp [E₃, idx2, v]⟩]
  let g : (r : Fin 3) → Fin (![n, n, n] r) := fun r ↦ (hex r).choose
  have he_eq : (univ.image fun r : Fin 3 ↦ φ ⟨r, g r⟩) = E₃ := eq_of_subset_of_card_le
    (fun _ hz ↦ by rcases mem_image.mp hz with ⟨r, _, rfl⟩; exact (hex r).choose_spec) (by
      rw [card_image_of_injective _ (fun _ _ hab ↦ congrArg Sigma.fst (hφInj hab)), card_fin]
      exact (card_insert_le _ _).trans (by
        have := card_insert_le (φ ⟨idx2 u, xj⟩) {φ ⟨idx2 v, xk⟩}; simp at this; omega))
  have he_mem := hφEd g; rw [he_eq] at he_mem; exact (mem_edges_colorClass_iff.mp he_mem).2

/-- Theorem 1.2 (Erdős–Hajnal): if `1 / 3 < mpair H`, then
`r(H, K_{n,n,n}^{(3)}) ≥ 2^{Ω_H(n)}`. -/
theorem ramsey3_Knnn_ge_of_one_third_lt_mpair {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) (hH : (1 / 3 : ℚ) < mpair H) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, (2 : ℝ) ^ (c * (n : ℝ)) ≤ (ramsey3 H (Knnn n) : ℝ) := by
  classical
  have hNot123 := not_is123Inducible_of_one_third_lt_mpair hH
  refine ⟨1 / 600, by norm_num, 300, fun n hn ↦ ?_⟩
  let q := n / 300; let N := 2 ^ q; let m := n / 3; have : NeZero m := ⟨by omega⟩
  let g₁₂₃ : Fin 3 → Fin 3 → Fin 3 → Bool := fun a b c ↦ !(decide (a = 0 ∧ b = 1 ∧ c = 2))
  let P := {S : Finset (Fin N) // #S = 2}
  let f₀ (ω : P → Fin 3) (S : Finset (Fin N)) := if h : #S = 2 then ω ⟨S, h⟩ else 0
  let col (ω : P → Fin 3) := pairColoring N 3 (f₀ ω) g₁₂₃
  have hNoRed : ∀ ω : P → Fin 3, ¬ H.Embeds ((Kn3 N).colorClass (col ω) false) := fun ω hE ↦ by
    rcases embeds_iff.mp hE with ⟨φ, hφ⟩; rw [isEmbed_iff, isHom_iff] at hφ
    let lo : LinearOrder V := LinearOrder.lift' φ hφ.1; let c (A : Finset V) := f₀ ω (A.image φ)
    refine hNot123 ((@is123Inducible_iff V _ H).mpr ⟨lo, c, fun u v w huv hvw he ↦ ?_⟩)
    have hcol := (mem_edges_colorClass_iff.mp
      (by simpa only [image_insert, image_singleton] using hφ.2 _ he)).2
    dsimp [col] at hcol; rw [pairCol_lt _ g₁₂₃ huv hvw] at hcol
    simp only [g₁₂₃, Bool.not_eq_false', decide_eq_true_eq] at hcol
    simpa only [c, image_insert, image_singleton, pair_comm (φ u) (φ w)] using hcol
  have hNotRamsey : ¬ (Kn3 N).IsEdgeRamsey₂ H (Knnn n) := by
    intro hR; let PCard := (univ : Finset (Fin N)).powersetCard m
    let Trips := (PCard ×ˢ PCard ×ˢ PCard).filter fun t ↦
      (∀ i ∈ t.1, ∀ j ∈ t.2.1, i < j) ∧ (∀ j ∈ t.2.1, ∀ k ∈ t.2.2, j < k)
    let badFor (t : Finset (Fin N) × Finset (Fin N) × Finset (Fin N)) := (univ : Finset
      (P → Fin 3)).filter fun ω ↦ ∀ i ∈ t.1, ∀ j ∈ t.2.1, ∀ k ∈ t.2.2, col ω {i, j, k} = true
    have hcover : (univ : Finset (P → Fin 3)) ⊆ Trips.biUnion badFor := fun ω _ ↦ by
      obtain ⟨I, J, K, hIc, hJc, hKc, hIJ, hJK, hAll⟩ := ord_tripartite (by omega)
        ((isEdgeRamsey₂_iff.mp hR (col ω)).elim (fun h ↦ absurd h (hNoRed ω)) id)
      exact mem_biUnion.mpr ⟨(I, J, K), mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, hIc⟩, mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hJc⟩,
        mem_powersetCard.mpr ⟨subset_univ _, hKc⟩⟩⟩, hIJ, hJK⟩, mem_filter.mpr ⟨mem_univ _, hAll⟩⟩
    have hbad_bound : ∀ t ∈ Trips, #(badFor t) ≤ 26 ^ (m ^ 2) * 3 ^ (Fintype.card P - 3 * m ^ 2) ∧
        3 * m ^ 2 ≤ Fintype.card P := fun t ht ↦ by
      obtain ⟨htP, hIJ, hJK⟩ := mem_filter.mp ht
      simp only [PCard, mem_product, mem_powersetCard, subset_univ, true_and] at htP
      let eqv {s : Finset (Fin N)} (hs : #s = m) : Fin m ≃ s :=
        (Fintype.equivFinOfCardEq (by simp [hs])).symm
      let eI := eqv htP.1; let eJ := eqv htP.2.1; let eK := eqv htP.2.2
      let fst : (Fin m × Fin m) × Fin 3 → Fin N
        | ((a, _), 0) => (eI a).1 | ((_, b), 1) => (eJ b).1 | ((a, _), 2) => (eI a).1
      let snd : (Fin m × Fin m) × Fin 3 → Fin N
        | ((_, b), 0) => (eJ b).1 | ((a, b), 1) => (eK (a + b)).1 | ((a, b), 2) => (eK (a + b)).1
      have hlt : ∀ u, fst u < snd u := by
        rintro ⟨⟨a, b⟩, r⟩; fin_cases r
        · exact hIJ _ (eI a).2 _ (eJ b).2
        · exact hJK _ (eJ b).2 _ (eK (a + b)).2
        · exact (hIJ _ (eI a).2 _ (eJ 0).2).trans (hJK _ (eJ 0).2 _ (eK (a + b)).2)
      let pOf (u : (Fin m × Fin m) × Fin 3) : P := ⟨{fst u, snd u}, card_pair (hlt u).ne⟩
      have hpOf_inj : Function.Injective pOf := by
        rintro ⟨⟨a₁, b₁⟩, r₁⟩ ⟨⟨a₂, b₂⟩, r₂⟩ heq
        have hp_eq {x₁ y₁ x₂ y₂ : Fin N} (h1 : x₁ < y₁) (h2 : x₂ < y₂)
            (h : ({x₁, y₁} : Finset (Fin N)) = {x₂, y₂}) : x₁ = x₂ ∧ y₁ = y₂ := by
          have hm1 := h ▸ mem_insert_self x₁ {y₁}
          have hm2 := h ▸ mem_insert_of_mem (mem_singleton_self y₁)
          simp only [mem_insert, mem_singleton] at hm1 hm2
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl <;>
            first | exact ⟨rfl, rfl⟩ | (exfalso; order)
        obtain ⟨hf, hs⟩ :=
          hp_eq (hlt ((a₁, b₁), r₁)) (hlt ((a₂, b₂), r₂)) (congrArg Subtype.val heq)
        fin_cases r₁ <;> fin_cases r₂ <;> dsimp [fst, snd] at hf hs <;> first
          | exact absurd hf (hIJ _ (eI _).2 _ (eJ _).2).ne
          | exact absurd hf.symm (hIJ _ (eI _).2 _ (eJ _).2).ne
          | exact absurd hs (hJK _ (eJ _).2 _ (eK _).2).ne
          | exact absurd hs.symm (hJK _ (eJ _).2 _ (eK _).2).ne
          | rw [eI.injective (Subtype.ext hf), eJ.injective (Subtype.ext hs)]
          | (have hb := eJ.injective (Subtype.ext hf); have hab := eK.injective (Subtype.ext hs)
             rw [hb] at hab; rw [hb, add_right_cancel hab])
          | (have ha := eI.injective (Subtype.ext hf); have hab := eK.injective (Subtype.ext hs)
             rw [ha] at hab; rw [ha, add_left_cancel hab])
      have hcardP : 3 * m ^ 2 ≤ Fintype.card P := by
        simpa [card_prod, Fintype.card_fin, sq, mul_comm, mul_left_comm, mul_assoc] using
          card_le_of_injective pOf hpOf_inj
      let S_used := univ.image pOf; let R_rem := {p : P // p ∉ S_used}
      have hR_rem_card : Fintype.card R_rem = Fintype.card P - 3 * m ^ 2 := by
        rw [card_subtype_compl (· ∈ S_used), card_coe, card_image_of_injective _ hpOf_inj,
          card_univ]
        simp only [card_prod, Fintype.card_fin, ← sq]; ring_nf
      let B : Finset (Fin 3 × Fin 3 × Fin 3) := univ.erase (0, 1, 2)
      let mapBad : badFor t → ((Fin m × Fin m) → B) × (R_rem → Fin 3) := fun ⟨ω, hω⟩ ↦
        (fun ab ↦ ⟨(ω (pOf (ab, 0)), ω (pOf (ab, 1)), ω (pOf (ab, 2))), mem_erase.mpr ⟨fun h012 ↦ by
          have hAll := (mem_filter.mp hω).2 _ (eI ab.1).2 _ (eJ ab.2).2 _ (eK (ab.1 + ab.2)).2
          dsimp [col] at hAll; rw [pairCol_lt _ g₁₂₃ (hIJ _ (eI ab.1).2 _ (eJ ab.2).2)
            (hJK _ (eJ ab.2).2 _ (eK (ab.1 + ab.2)).2)] at hAll
          have fv {S : Finset (Fin N)} (h : #S = 2) : f₀ ω S = ω ⟨S, h⟩ := by dsimp [f₀]; simp [h]
          rw [fv (pOf (ab, 0)).2, fv (pOf (ab, 1)).2, pair_comm (eK _).1,
            fv (pOf (ab, 2)).2] at hAll
          simp only [Prod.mk.injEq] at h012
          simp [g₁₂₃, h012] at hAll, mem_univ _⟩⟩,
          fun r ↦ ω r.1)
      have hmap_inj : Function.Injective mapBad := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext <| funext
        fun p ↦ if hp : p ∈ S_used then by
          rcases mem_image.mp hp with ⟨⟨ab, r⟩, _, rfl⟩
          have hfc := congrFun (congrArg Prod.fst h) ab
          fin_cases r <;>
            [exact congrArg (·.1.1) hfc; exact congrArg (·.1.2.1) hfc; exact congrArg (·.1.2.2) hfc]
        else congrFun (congrArg Prod.snd h) ⟨p, hp⟩
      have hcard_le := card_le_of_injective mapBad hmap_inj; rw [card_coe] at hcard_le
      refine ⟨hcard_le.trans_eq ?_, hcardP⟩; simp only [card_prod, card_fun, card_coe,
        show #B = 26 by decide, Fintype.card_fin, hR_rem_card, ← sq]
    rcases Trips.eq_empty_or_nonempty with hEmp | ⟨t₀, ht₀⟩
    · have h0 := card_le_card hcover; simp [hEmp] at h0
    · have hcardP := (hbad_bound t₀ ht₀).2
      have hTrips_le : #Trips ≤ N ^ (3 * m) := (card_filter_le _ _).trans <| by
        have hP : #PCard ≤ N ^ m := by
          rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_le_pow _ _
        rw [card_product, card_product]; exact (Nat.mul_le_mul hP (Nat.mul_le_mul hP hP)).trans_eq
          (by rw [← pow_add, ← pow_add]; congr 1; omega)
      let cB := 26 ^ (m ^ 2) * 3 ^ (Fintype.card P - 3 * m ^ 2)
      have hsum_nat : 3 ^ Fintype.card P ≤ N ^ (3 * m) * cB := by
        rw [← Fintype.card_fin 3, ← card_fun, ← card_univ]
        exact (card_le_card hcover).trans ((card_biUnion_le.trans <| (sum_le_sum fun t ht ↦
          (hbad_bound t ht).1).trans_eq (by rw [sum_const, smul_eq_mul])).trans
            (Nat.mul_le_mul_right _ hTrips_le))
      have h27 : 27 ^ (m ^ 2) ≤ N ^ (3 * m) * 26 ^ (m ^ 2) := by
        rw [show 3 ^ Fintype.card P = 27 ^ (m ^ 2) * 3 ^ (Fintype.card P - 3 * m ^ 2) by
          rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_add, Nat.add_sub_of_le hcardP],
          ← mul_assoc] at hsum_nat
        exact Nat.le_of_mul_le_mul_right hsum_nat (Nat.pow_pos (by norm_num))
      have hlt27 : N ^ (3 * m) * 26 ^ (m ^ 2) < 27 ^ (m ^ 2) := by
        let r := 3 * q * m; let a := m ^ 2 - 26 * r; have h78 : 78 * q < m := by omega
        have hk : 26 * r < m ^ 2 := by dsimp [r]; nlinarith [sq m]
        calc N ^ (3 * m) * 26 ^ (m ^ 2) = (2 * 26 ^ 26) ^ r * 26 ^ a := by
              dsimp only [N, r, a]; rw [← pow_mul, show q * (3 * m) = 3 * q * m by ring, mul_pow,
                ← pow_mul, mul_assoc (2 ^ _), ← pow_add, Nat.add_sub_of_le hk.le]
          _ ≤ (27 ^ 26) ^ r * 26 ^ a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
          _ < (27 ^ 26) ^ r * 27 ^ a := Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left (by norm_num) (by omega)) (by positivity)
          _ = 27 ^ (m ^ 2) := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hk.le]
      omega
  have hN_lt : N < ramsey3 H (Knnn n) :=
    by_contra fun hle ↦ hNotRamsey (edgeRamseyNumber₂_le_iff.mp (not_lt.mp hle))
  have h1 : (1 / 600 : ℝ) * (n : ℝ) ≤ q := by
    have : (n : ℝ) ≤ 600 * q := (by exact_mod_cast (by omega : n ≤ 600 * q)); linarith
  calc (2 : ℝ) ^ ((1 / 600 : ℝ) * (n : ℝ)) ≤ (2 : ℝ) ^ (q : ℝ) :=
        rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = N := by rw [rpow_natCast]; norm_cast
    _ ≤ ramsey3 H (Knnn n) := by exact_mod_cast hN_lt.le

end
end Papers.arxiv_2404_02021
