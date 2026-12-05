module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Mastikhina, Oleg Senkevich, Dmitry
   Sirotkin, Danila Demin, Stanislav Moiseev, "An improvement of degree-based hashing (DBH)
   graph partition method, using a novel metric", arXiv:2404.07624,
   https://arxiv.org/abs/2404.07624. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2404_07624.Metrics

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DBH, DBH-X, and General Vertex-Based Edge Partitioners

Formalization of Sections 3.2, 4, and the combinatorial foundation of Sections 5.1–5.2
(`main.tex:179-196`, `main.tex:224-312`, `main.tex:329-352`, `main.tex:424-453`) of Mastikhina,
Senkevich, Sirotkin, Demin, and Moiseev, *An improvement of degree-based hashing (DBH) graph
partition method, using a novel metric* (`arXiv:2404.07624`), proved under standard Lean axioms.

## Main definitions

- `EndpointSelector`: an orientation choosing one incident endpoint of each edge of `G`.
- `vertexHashedPartition`: the edge partition induced by an `EndpointSelector` and a vertex hash.
- `decentralCount` (`h_v`), `centralIndicator` (`g_v`), and `hashedEndpoints` (`S(v)`):
  decentrally hashed edge counts and effective hashed endpoint sets (`main.tex:331, 343-346`).
- `dbhSelector`, `dbhVertexHash`, `dbhPartition`: the DBH algorithm (Section 3.2).
- `dbhXSelector`, `highDegreeVertices`, `lowDegreeVertices`: threshold-`τ` DBH-X (Section 4.1).
- `whichSet`, `dbhXPartition`: full DBH-X with spread parameter (Sections 4.2–4.3).

## Main results

- `card_hashedEndpoints_eq`: `|S(v)| = h_v + g_v` for every vertex `v`.
- `decentralCount_add_centralIndicator_le_degree`: `h_v + g_v ≤ d_v`.
- `sum_decentralCount_eq_card_edges` and `two_mul_sum_decentralCount_eq_sum_degrees`:
  `∑_v h_v = |E| = (1 / 2) * ∑_v d_v` (`main.tex:351`).
- `decentralCount_dbhX_eq_dbh_of_high`: `h_v = \overline{h_v}` on `V_high` (`main.tex:452`).
- `decentralCount_dbhX_low_eq`: exact neighbor count of `\overline{h_v}` on `V_low`
  (`main.tex:452`).
- `dbhXPartition_spread_one`: `spread = 1` reduces `dbhXPartition` to threshold DBH-X.
-/

public section

namespace Papers.arxiv_2404_07624

section GeneralVertexHashing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An endpoint selector (graph orientation) on a finite simple graph `G`: chooses one incident
endpoint `choose e ∈ e` for every edge `e` of `G` (`main.tex:329-332`). -/
@[ext]
structure EndpointSelector (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The chosen endpoint used to hash edge `e`. -/
  choose : G.edgeFinset → V
  /-- The chosen vertex is an endpoint of `e`. -/
  choose_mem : ∀ e : G.edgeFinset, choose e ∈ (e : Sym2 V)

/-- The edge partition induced by an endpoint selector `orient` and a vertex hash function
`vh : V → Fin m`, assigning edge `e` to partition `vh (orient.choose e)`. -/
def vertexHashedPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) {m : ℕ} (vh : V → Fin m) : G.edgeFinset → Fin m :=
  fun e ↦ vh (orient.choose e)

/-- The number `h_v` of edges incident to `v` that are decentrally hashed (hashed by the neighbor
of `v` rather than by `v` itself; `main.tex:331`). -/
def decentralCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) : ℕ :=
  (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v).card

/-- The indicator `g_v` equal to `1` if `h_v < d_v` (at least one incident edge of `v` is hashed
centrally by `v`) and `0` if `h_v = d_v` (`main.tex:343-346`). -/
def centralIndicator (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) : ℕ :=
  if decentralCount G orient v < G.degree v then 1 else 0

/-- The set `S(v)` of vertices whose hash values determine which partitions contain replicas of
vertex `v`: `{orient.choose e | e incident to v}`. -/
def hashedEndpoints (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) : Finset V :=
  (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)).image orient.choose

omit [Fintype V] [DecidableEq V] in
/-- Two distinct vertices lying in a `Sym2 V` element determine that element uniquely. -/
private theorem sym2_eq_mk_of_mem_of_mem_of_ne {a b : V} {e : Sym2 V}
    (ha : a ∈ e) (hb : b ∈ e) (hab : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hab rfl).elim

/-- The number of edges in `G.edgeFinset` incident to `v` equals `G.degree v`. -/
private theorem card_incident_edgeFinset_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun e _ ↦ (e : Sym2 V)) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_incidenceFinset]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.property, he⟩
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro s hs
    rw [SimpleGraph.mem_incidenceFinset] at hs
    exact ⟨⟨s, SimpleGraph.mem_edgeFinset.mpr hs.1⟩,
      by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs.2], rfl⟩

/-- Indicator characterization of `centralIndicator` (`main.tex:343-346`):
`g_v = 1` if `h_v < d_v`, and `0` otherwise. -/
theorem centralIndicator_eq_ite (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) :
    centralIndicator G orient v = if decentralCount G orient v < G.degree v then 1 else 0 := by
  rfl

/-- `v` appears in partition `j` under `vertexHashedPartition` iff some vertex in
`hashedEndpoints G orient v` hashes to `j`. -/
theorem mem_partVertices_vertexHashedPartition_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) {m : ℕ} (vh : V → Fin m) (j : Fin m) (v : V) :
    v ∈ partVertices G (vertexHashedPartition G orient vh) j ↔
      ∃ w ∈ hashedEndpoints G orient v, vh w = j := by
  rw [mem_partVertices_iff]
  constructor
  · rintro ⟨e, he_hash, hv_mem⟩
    refine ⟨orient.choose e, ?_, he_hash⟩
    rw [hashedEndpoints, Finset.mem_image]
    exact ⟨e, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hv_mem], rfl⟩
  · rintro ⟨w, hw_mem, hw_hash⟩
    rw [hashedEndpoints, Finset.mem_image] at hw_mem
    rcases hw_mem with ⟨e, he_inc, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he_inc
    exact ⟨e, hw_hash, he_inc⟩

/-- The count of decentrally hashed edges `h_v` never exceeds the vertex degree `d_v`. -/
theorem decentralCount_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) :
    decentralCount G orient v ≤ G.degree v := by
  rw [← card_incident_edgeFinset_eq_degree G v, decentralCount]
  refine Finset.card_le_card fun e he ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.1

/-- `h_v + g_v ≤ d_v` for every vertex `v` (`main.tex:339, 362-364`). -/
theorem decentralCount_add_centralIndicator_le_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) :
    decentralCount G orient v + centralIndicator G orient v ≤ G.degree v := by
  have hle := decentralCount_le_degree G orient v
  unfold centralIndicator
  split_ifs with hlt <;> omega

/-- Key combinatorial identity for **Theorem 5.2**: the number of distinct endpoints whose hash
values affect vertex `v` equals `h_v + g_v`. -/
theorem card_hashedEndpoints_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) (v : V) :
    (hashedEndpoints G orient v).card =
      decentralCount G orient v + centralIndicator G orient v := by
  let inc : Finset G.edgeFinset := Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V)
  let dec : Finset G.edgeFinset :=
    Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v
  let cen : Finset G.edgeFinset :=
    Finset.univ.filter fun e : G.edgeFinset ↦ v ∈ (e : Sym2 V) ∧ orient.choose e = v
  have hinc_union : inc = dec ∪ cen := by
    ext e
    simp only [inc, dec, cen, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint dec cen := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [dec, cen, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.2 h2.2
  have hcard_sum : dec.card + cen.card = G.degree v := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hinc_union]
    exact card_incident_edgeFinset_eq_degree G v
  have hinj_dec : Set.InjOn orient.choose (dec : Set G.edgeFinset) := by
    intro e₁ he₁ e₂ he₂ heq
    simp only [dec, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have h1 : (e₁ : Sym2 V) = s(v, orient.choose e₁) :=
      sym2_eq_mk_of_mem_of_mem_of_ne he₁.1 (orient.choose_mem e₁) he₁.2.symm
    have h2 : (e₂ : Sym2 V) = s(v, orient.choose e₂) :=
      sym2_eq_mk_of_mem_of_mem_of_ne he₂.1 (orient.choose_mem e₂) he₂.2.symm
    exact Subtype.ext (by rw [h1, h2, heq])
  have hdec_img_card : (dec.image orient.choose).card = decentralCount G orient v := by
    rw [Finset.card_image_of_injOn hinj_dec]
    rfl
  have hv_not_mem_dec : v ∉ dec.image orient.choose := by
    rw [Finset.mem_image]
    rintro ⟨e, he, hchoose⟩
    simp only [dec, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact he.2 hchoose
  have hhashed_eq :
      hashedEndpoints G orient v = dec.image orient.choose ∪ cen.image orient.choose := by
    rw [hashedEndpoints, ← Finset.image_union, ← hinc_union]
  rw [hhashed_eq]
  unfold centralIndicator
  by_cases hlt : decentralCount G orient v < G.degree v
  · simp only [hlt, ↓reduceIte]
    have hcen_ne : cen.Nonempty := by
      rw [← Finset.card_pos]
      have : dec.card = decentralCount G orient v := rfl
      omega
    have hcen_img : cen.image orient.choose = {v} := by
      ext w
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨e, he, rfl⟩
        simp only [cen, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact he.2
      · rintro rfl
        rcases hcen_ne with ⟨e, he⟩
        have he' := he
        simp only [cen, Finset.mem_filter, Finset.mem_univ, true_and] at he'
        exact ⟨e, he, he'.2⟩
    rw [hcen_img, Finset.union_comm, Finset.singleton_union,
      Finset.card_insert_of_notMem hv_not_mem_dec, hdec_img_card]
  · simp only [hlt, ↓reduceIte]
    have hcen_empty : cen = ∅ := by
      rw [← Finset.card_eq_zero]
      have : dec.card = decentralCount G orient v := rfl
      omega
    rw [hcen_empty, Finset.image_empty, Finset.union_empty, hdec_img_card, add_zero]

/-- Exactly one endpoint of every edge is decentrally hashed, so `∑_v h_v = |E|`
(`main.tex:351`). -/
theorem sum_decentralCount_eq_card_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) :
    ∑ v : V, decentralCount G orient v = G.edgeFinset.card := by
  have hswap :
      ∑ v : V, decentralCount G orient v =
        ∑ e : G.edgeFinset,
          (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v).card := by
    have hL : ∑ v : V, decentralCount G orient v =
        ∑ v : V, ∑ e : G.edgeFinset, if v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [decentralCount, Finset.sum_boole]
      simp only [Nat.cast_id]
    have hR : ∑ e : G.edgeFinset,
        (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v).card =
        ∑ e : G.edgeFinset, ∑ v : V, if v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v then 1 else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_boole]
      simp only [Nat.cast_id]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hone : ∀ e : G.edgeFinset,
      (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v).card = 1 := by
    intro e
    have hmem := orient.choose_mem e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hs)
      rw [Sym2.mem_iff] at hmem
      rcases hmem with hca | hcb
      · have hset :
            (Finset.univ.filter fun v : V ↦ v ∈ s(a, b) ∧ orient.choose ⟨s(a, b), hs⟩ ≠ v) =
              {b} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, hca,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · exact (hne rfl).elim
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hab⟩
        rw [hset, Finset.card_singleton]
      · have hset :
            (Finset.univ.filter fun v : V ↦ v ∈ s(a, b) ∧ orient.choose ⟨s(a, b), hs⟩ ≠ v) =
              {a} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, hcb,
            Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hne⟩
            · rfl
            · exact (hne rfl).elim
          · rintro rfl
            exact ⟨Or.inl rfl, hab.symm⟩
        rw [hset, Finset.card_singleton]
  calc ∑ e : G.edgeFinset,
        (Finset.univ.filter fun v : V ↦ v ∈ (e : Sym2 V) ∧ orient.choose e ≠ v).card
      = ∑ _e : G.edgeFinset, 1 := Finset.sum_congr rfl fun e _ ↦ hone e
    _ = G.edgeFinset.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]

/-- Handshake identity for decentrally hashed edges (`main.tex:351`):
`2 * ∑_v h_v = ∑_v d_v` (i.e., `∑_v h_v = (1 / 2) * ∑_v d_v`). -/
theorem two_mul_sum_decentralCount_eq_sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (orient : EndpointSelector G) :
    2 * ∑ v : V, decentralCount G orient v = ∑ v : V, G.degree v := by
  rw [sum_decentralCount_eq_card_edges, G.sum_degrees_eq_twice_card_edges]

end GeneralVertexHashing

section DBHAndDBHX

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Symmetric DBH endpoint choice on an unordered pair `s(u, v)`: picks the endpoint with smaller
degree, breaking equal-degree ties by smaller vertex ID (`main.tex:184-188, 234-236, 249`). -/
private def dbhPairChoice (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : V :=
  if G.degree u < G.degree v ∨ (G.degree u = G.degree v ∧ u ≤ v) then u else v

private theorem dbhPairChoice_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    dbhPairChoice G u v = dbhPairChoice G v u := by
  unfold dbhPairChoice
  rcases lt_trichotomy (G.degree u) (G.degree v) with hlt | heq | hgt
  · have h1 : G.degree u < G.degree v ∨ (G.degree u = G.degree v ∧ u ≤ v) := Or.inl hlt
    have h2 : ¬ (G.degree v < G.degree u ∨ (G.degree v = G.degree u ∧ v ≤ u)) := by omega
    simp only [h1, h2, ↓reduceIte]
  · rcases lt_trichotomy u v with huv | rfl | hvu
    · have h1 : G.degree u < G.degree v ∨ (G.degree u = G.degree v ∧ u ≤ v) :=
        Or.inr ⟨heq, huv.le⟩
      have h2 : ¬ (G.degree v < G.degree u ∨ (G.degree v = G.degree u ∧ v ≤ u)) := by
        rintro (h | ⟨_, hle⟩)
        · omega
        · exact not_le_of_gt huv hle
      simp only [h1, h2, ↓reduceIte]
    · rfl
    · have h1 : ¬ (G.degree u < G.degree v ∨ (G.degree u = G.degree v ∧ u ≤ v)) := by
        rintro (h | ⟨_, hle⟩)
        · omega
        · exact not_le_of_gt hvu hle
      have h2 : G.degree v < G.degree u ∨ (G.degree v = G.degree u ∧ v ≤ u) :=
        Or.inr ⟨heq.symm, hvu.le⟩
      simp only [h1, h2, ↓reduceIte]
  · have h1 : ¬ (G.degree u < G.degree v ∨ (G.degree u = G.degree v ∧ u ≤ v)) := by omega
    have h2 : G.degree v < G.degree u ∨ (G.degree v = G.degree u ∧ v ≤ u) := Or.inl hgt
    simp only [h1, h2, ↓reduceIte]

/-- Symmetric DBH-X threshold endpoint choice on `s(u, v)` (`main.tex:231-246`): applies DBH when
at least one endpoint has degree `> τ`, and picks `min u v` when both endpoints have degree `≤ τ`.
-/
private def dbhXPairChoice (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) (u v : V) : V :=
  if τ < G.degree u ∨ τ < G.degree v then dbhPairChoice G u v else min u v

private theorem dbhXPairChoice_symm (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) (u v : V) :
    dbhXPairChoice G τ u v = dbhXPairChoice G τ v u := by
  unfold dbhXPairChoice
  by_cases h : τ < G.degree u ∨ τ < G.degree v
  · have h' : τ < G.degree v ∨ τ < G.degree u := h.symm
    simp only [h, h', ↓reduceIte, dbhPairChoice_symm]
  · have h' : ¬ (τ < G.degree v ∨ τ < G.degree u) := fun hc ↦ h hc.symm
    simp only [h, h', ↓reduceIte, min_comm]

/-- The DBH endpoint selector (Section 3.2, `main.tex:184-188`). -/
def dbhSelector (G : SimpleGraph V) [DecidableRel G.Adj] : EndpointSelector G where
  choose e := Sym2.lift ⟨dbhPairChoice G, dbhPairChoice_symm G⟩ e.1
  choose_mem e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      change dbhPairChoice G u v ∈ s(u, v)
      unfold dbhPairChoice
      split_ifs
      · exact Sym2.mem_mk_left u v
      · exact Sym2.mem_mk_right u v

/-- The threshold-`τ` DBH-X endpoint selector (Section 4.1, `main.tex:231-246`). -/
def dbhXSelector (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) : EndpointSelector G where
  choose e := Sym2.lift ⟨dbhXPairChoice G τ, dbhXPairChoice_symm G τ⟩ e.1
  choose_mem e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      change dbhXPairChoice G τ u v ∈ s(u, v)
      unfold dbhXPairChoice
      split_ifs
      · unfold dbhPairChoice
        split_ifs
        · exact Sym2.mem_mk_left u v
        · exact Sym2.mem_mk_right u v
      · rcases le_total u v with h | h
        · rw [min_eq_left h]; exact Sym2.mem_mk_left u v
        · rw [min_eq_right h]; exact Sym2.mem_mk_right u v

/-- Modular vertex hash `vertexHash(v, m) = vid(v) mod m` (`main.tex:193`,
`main.tex:288`). -/
def dbhVertexHash (vid : V → ℕ) {m : ℕ} (hm : 0 < m) (v : V) : Fin m :=
  ⟨vid v % m, Nat.mod_lt _ hm⟩

/-- The DBH edge partitioner (Section 3.2, `main.tex:184-194`). -/
def dbhPartition (G : SimpleGraph V) [DecidableRel G.Adj] (vid : V → ℕ)
    {m : ℕ} (hm : 0 < m) : G.edgeFinset → Fin m :=
  vertexHashedPartition G (dbhSelector G) (dbhVertexHash vid hm)

/-- High-degree vertices `V_high = {v ∈ V | d_v > τ}` (`main.tex:426`). -/
def highDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ τ < G.degree v

/-- Low-degree vertices `V_low = {v ∈ V | d_v ≤ τ}` (`main.tex:426`). -/
def lowDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v ≤ τ

omit [LinearOrder V] in
/-- `V_high` and `V_low` are disjoint (`main.tex:426`). -/
theorem disjoint_high_low_degreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) :
    Disjoint (highDegreeVertices G τ) (lowDegreeVertices G τ) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [highDegreeVertices, lowDegreeVertices, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1 h2
  omega

/-- `V_high ∪ V_low = V` (`main.tex:426`). -/
theorem high_union_low_degreeVertices_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ) :
    highDegreeVertices G τ ∪ lowDegreeVertices G τ = Finset.univ := by
  ext v
  simp only [highDegreeVertices, lowDegreeVertices, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  omega

/-- On every edge incident to a high-degree vertex `v ∈ V_high`, DBH-X chooses the exact same
endpoint as DBH (`main.tex:428, 452`). -/
theorem dbhXSelector_eq_dbhSelector_of_high (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    {v : V} (hv : v ∈ highDegreeVertices G τ) {e : G.edgeFinset} (he : v ∈ (e : Sym2 V)) :
    (dbhXSelector G τ).choose e = (dbhSelector G).choose e := by
  simp only [highDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    change dbhXPairChoice G τ a b = dbhPairChoice G a b
    rw [Sym2.mem_iff] at he
    unfold dbhXPairChoice
    rcases he with rfl | rfl
    · simp only [hv, true_or, ↓reduceIte]
    · simp only [hv, or_true, ↓reduceIte]

/-- For every high-degree vertex `v ∈ V_high`, the DBH-X decentralized count equals the DBH
decentralized count: `\overline{h_v} = h_v` (`main.tex:452`). -/
theorem decentralCount_dbhX_eq_dbh_of_high (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    {v : V} (hv : v ∈ highDegreeVertices G τ) :
    decentralCount G (dbhXSelector G τ) v = decentralCount G (dbhSelector G) v := by
  unfold decentralCount
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hmem, hne⟩
    exact ⟨hmem, by rwa [← dbhXSelector_eq_dbhSelector_of_high G τ hv hmem]⟩
  · rintro ⟨hmem, hne⟩
    exact ⟨hmem, by rwa [dbhXSelector_eq_dbhSelector_of_high G τ hv hmem]⟩

/-- For every high-degree vertex `v ∈ V_high`, the central indicator `g_v` also agrees between
DBH-X and DBH (`main.tex:447, 452`). -/
theorem centralIndicator_dbhX_eq_dbh_of_high (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    {v : V} (hv : v ∈ highDegreeVertices G τ) :
    centralIndicator G (dbhXSelector G τ) v = centralIndicator G (dbhSelector G) v := by
  unfold centralIndicator
  rw [decentralCount_dbhX_eq_dbh_of_high G τ hv]

/-- Exact neighbor characterization of `h_v` under DBH (`main.tex:452`): `h_v` equals the number
of neighbors `w` of `v` with smaller degree, or equal degree and smaller vertex ID. -/
theorem decentralCount_dbh_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    decentralCount G (dbhSelector G) v =
      ((G.neighborFinset v).filter fun w ↦
        G.degree w < G.degree v ∨ (G.degree w = G.degree v ∧ w < v)).card := by
  unfold decentralCount
  refine Finset.card_bij (fun e _ ↦ (dbhSelector G).choose e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hv_mem, hne⟩
    set w := (dbhSelector G).choose e with hw_def
    have hw_mem : w ∈ (e : Sym2 V) := (dbhSelector G).choose_mem e
    have he_eq : (e : Sym2 V) = s(v, w) := sym2_eq_mk_of_mem_of_mem_of_ne hv_mem hw_mem hne.symm
    have hadj : G.Adj v w := by
      have hmem_e : s(v, w) ∈ G.edgeSet := he_eq ▸ SimpleGraph.mem_edgeFinset.mp e.property
      exact G.mem_edgeSet.mp hmem_e
    have hchoose_vw : dbhPairChoice G v w = w := by
      have h1 : (dbhSelector G).choose e =
          Sym2.lift ⟨dbhPairChoice G, dbhPairChoice_symm G⟩ s(v, w) := by
        change Sym2.lift ⟨dbhPairChoice G, dbhPairChoice_symm G⟩ (e : Sym2 V) = _
        rw [he_eq]
      exact h1.symm.trans hw_def.symm
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨hadj, ?_⟩
    unfold dbhPairChoice at hchoose_vw
    by_cases hcond : G.degree v < G.degree w ∨ (G.degree v = G.degree w ∧ v ≤ w)
    · exfalso
      simp only [hcond, ↓reduceIte] at hchoose_vw
      exact hne hchoose_vw.symm
    · rcases lt_trichotomy (G.degree w) (G.degree v) with hlt | heq | hgt
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        by_contra hnot
        exact hcond (Or.inr ⟨heq.symm, le_of_not_gt hnot⟩)
      · exact (hcond (Or.inl hgt)).elim
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have h1 := sym2_eq_mk_of_mem_of_mem_of_ne he₁.1 ((dbhSelector G).choose_mem e₁) he₁.2.symm
    have h2 := sym2_eq_mk_of_mem_of_mem_of_ne he₂.1 ((dbhSelector G).choose_mem e₂) he₂.2.symm
    exact Subtype.ext (by rw [h1, h2, heq])
  · intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨hadj, hord⟩
    let e : G.edgeFinset := ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩
    have hne_wv : w ≠ v := (G.ne_of_adj hadj).symm
    have hchoose : (dbhSelector G).choose e = w := by
      change dbhPairChoice G v w = w
      unfold dbhPairChoice
      have hnot : ¬ (G.degree v < G.degree w ∨ (G.degree v = G.degree w ∧ v ≤ w)) := by
        rcases hord with hlt | ⟨heq, hlt⟩
        · omega
        · rintro (h | ⟨_, hle⟩)
          · omega
          · exact not_le_of_gt hlt hle
      simp only [hnot, ↓reduceIte]
    refine ⟨e, ?_, hchoose⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Sym2.mem_mk_left v w, by rw [hchoose]; exact hne_wv⟩

/-- Exact characterization of `\overline{h_v}` on low-degree vertices (`main.tex:452`): for
`v ∈ V_low`, `\overline{h_v}` equals the number of neighbors `w` of `v` with `d_w ≤ τ` and
`w < v` (low-to-high edges are hashed centrally by `v`). -/
theorem decentralCount_dbhX_low_eq (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    {v : V} (hv : v ∈ lowDegreeVertices G τ) :
    decentralCount G (dbhXSelector G τ) v =
      ((G.neighborFinset v).filter fun w ↦ G.degree w ≤ τ ∧ w < v).card := by
  simp only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  unfold decentralCount
  refine Finset.card_bij (fun e _ ↦ (dbhXSelector G τ).choose e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨hv_mem, hne⟩
    set w := (dbhXSelector G τ).choose e with hw_def
    have hw_mem : w ∈ (e : Sym2 V) := (dbhXSelector G τ).choose_mem e
    have he_eq : (e : Sym2 V) = s(v, w) := sym2_eq_mk_of_mem_of_mem_of_ne hv_mem hw_mem hne.symm
    have hadj : G.Adj v w := by
      have hmem_e : s(v, w) ∈ G.edgeSet := he_eq ▸ SimpleGraph.mem_edgeFinset.mp e.property
      exact G.mem_edgeSet.mp hmem_e
    have hchoose_vw : dbhXPairChoice G τ v w = w := by
      have h1 : (dbhXSelector G τ).choose e =
          Sym2.lift ⟨dbhXPairChoice G τ, dbhXPairChoice_symm G τ⟩ s(v, w) := by
        change Sym2.lift ⟨dbhXPairChoice G τ, dbhXPairChoice_symm G τ⟩ (e : Sym2 V) = _
        rw [he_eq]
      exact h1.symm.trans hw_def.symm
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨hadj, ?_⟩
    by_cases hw_hi : τ < G.degree w
    · exfalso
      have hbranch : dbhXPairChoice G τ v w = dbhPairChoice G v w := by
        unfold dbhXPairChoice
        simp only [hw_hi, or_true, ↓reduceIte]
      have hlt : G.degree v < G.degree w := lt_of_le_of_lt hv hw_hi
      have hdbh : dbhPairChoice G v w = v := by
        unfold dbhPairChoice
        simp only [hlt, true_or, ↓reduceIte]
      rw [hbranch, hdbh] at hchoose_vw
      exact hne hchoose_vw.symm
    · have hw_le : G.degree w ≤ τ := Nat.le_of_not_lt hw_hi
      have hbranch : dbhXPairChoice G τ v w = min v w := by
        unfold dbhXPairChoice
        have hnot : ¬ (τ < G.degree v ∨ τ < G.degree w) := by omega
        simp only [hnot, ↓reduceIte]
      rw [hbranch] at hchoose_vw
      have hw_le_v : w ≤ v := by
        have := min_le_left v w
        rwa [hchoose_vw] at this
      exact ⟨hw_le, lt_of_le_of_ne hw_le_v hne⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have h1 := sym2_eq_mk_of_mem_of_mem_of_ne he₁.1 ((dbhXSelector G τ).choose_mem e₁) he₁.2.symm
    have h2 := sym2_eq_mk_of_mem_of_mem_of_ne he₂.1 ((dbhXSelector G τ).choose_mem e₂) he₂.2.symm
    exact Subtype.ext (by rw [h1, h2, heq])
  · intro w hw
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨hadj, hw_le, hw_lt⟩
    let e : G.edgeFinset := ⟨s(v, w), SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩
    have hchoose : (dbhXSelector G τ).choose e = w := by
      change dbhXPairChoice G τ v w = w
      unfold dbhXPairChoice
      have hnot : ¬ (τ < G.degree v ∨ τ < G.degree w) := by omega
      simp only [hnot, ↓reduceIte, min_eq_right hw_lt.le]
    refine ⟨e, ?_, hchoose⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Sym2.mem_mk_left v w, by rw [hchoose]; exact ne_of_lt hw_lt⟩

/-- For every `v ∈ V_low`, `h_v ≤ τ` under DBH (`main.tex:452`). -/
theorem decentralCount_dbh_le_threshold_of_low (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    {v : V} (hv : v ∈ lowDegreeVertices G τ) :
    decentralCount G (dbhSelector G) v ≤ τ := by
  simp only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact (decentralCount_le_degree G (dbhSelector G) v).trans hv

/-- For every `v ∈ V_low`, `\overline{h_v} ≤ τ` under DBH-X (`main.tex:452`). -/
theorem decentralCount_dbhX_le_threshold_of_low (G : SimpleGraph V) [DecidableRel G.Adj] (τ : ℕ)
    {v : V} (hv : v ∈ lowDegreeVertices G τ) :
    decentralCount G (dbhXSelector G τ) v ≤ τ := by
  simp only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact (decentralCount_le_degree G (dbhXSelector G τ) v).trans hv

/-- Spread set assignment `whichSet(u, v) = (vid(u) + vid(v)) mod spread`
(`\label{eq:partitionset}`, `main.tex:260`). -/
def whichSet (vid : V → ℕ) (spread : ℕ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ (vid u + vid v) % spread, fun u v ↦ by dsimp only; rw [add_comm]⟩ e

/-- The full DBH-X edge partitioner with threshold `τ` and spread parameter `spread` dividing
`numParts` (Section 4.3, `\label{eq:partsInSet}`–`main.tex:309`). -/
def dbhXPartition (G : SimpleGraph V) [DecidableRel G.Adj] (vid : V → ℕ)
    (τ numParts spread : ℕ) (hnum : 0 < numParts) (hspread : 0 < spread)
    (hdvd : spread ∣ numParts) (e : G.edgeFinset) : Fin numParts :=
  let partsInSet := numParts / spread
  have hparts_pos : 0 < partsInSet := Nat.div_pos (Nat.le_of_dvd hnum hdvd) hspread
  let v := (dbhXSelector G τ).choose e
  let ws := whichSet vid spread e.1
  ⟨vid v % partsInSet + ws * partsInSet, by
    have hws_lt : ws < spread := by
      rcases e with ⟨s, _⟩
      induction s using Sym2.ind with
      | _ a b => exact Nat.mod_lt _ hspread
    have hvh_lt : vid v % partsInSet < partsInSet := Nat.mod_lt _ hparts_pos
    have hmul : spread * partsInSet = numParts := Nat.mul_div_cancel' hdvd
    have hws_le : ws + 1 ≤ spread := hws_lt
    calc vid v % partsInSet + ws * partsInSet
        < partsInSet + ws * partsInSet := Nat.add_lt_add_right hvh_lt _
      _ = (ws + 1) * partsInSet := by ring
      _ ≤ spread * partsInSet := Nat.mul_le_mul_right partsInSet hws_le
      _ = numParts := hmul⟩

/-- Setting `spread = 1` reduces the full DBH-X partitioner to threshold-`τ` vertex-hashed
partitioning (`main.tex:293-309`). -/
theorem dbhXPartition_spread_one (G : SimpleGraph V) [DecidableRel G.Adj] (vid : V → ℕ)
    (τ numParts : ℕ) (hnum : 0 < numParts) :
    dbhXPartition G vid τ numParts 1 hnum (by omega) (one_dvd numParts) =
      vertexHashedPartition G (dbhXSelector G τ) (dbhVertexHash vid hnum) := by
  funext e
  ext
  change vid ((dbhXSelector G τ).choose e) % (numParts / 1) +
      whichSet vid 1 e.1 * (numParts / 1) =
    vid ((dbhXSelector G τ).choose e) % numParts
  have hws : whichSet vid 1 e.1 = 0 := by
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | _ a b => exact Nat.mod_one _
  rw [hws, zero_mul, add_zero, Nat.div_one]

end DBHAndDBHX

end Papers.arxiv_2404_07624
