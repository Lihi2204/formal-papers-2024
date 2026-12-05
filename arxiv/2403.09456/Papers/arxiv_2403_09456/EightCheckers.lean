module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jagdeep Singh, Vaidy Sivaraman,
   "Edge-apexing in hereditary classes of graphs", arXiv:2403.09456,
   https://arxiv.org/abs/2403.09456, DOI: https://doi.org/10.1016/j.disc.2024.114234. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09456.SevenSeeds

/-!
# Order-8 Extension Filter, Disjoint-`P₄` Verifiers, and Reduction Theorem

Certificate verification infrastructure showing that every 8-vertex minimal forbidden induced
subgraph for `EdgeApexClass CographClass` contains two vertex-disjoint induced `P₄`s.

## Main declarations

- **Extension & degree filtering**: `exists_iso_fastExtendMask_last`, `quads8Lit`, `maskDeg`,
  `deg7OfW`, `maskEightFilter`, `maskEightFilter_of_iso`, `exists_equiv_min_deg_p4`.
- **Disjoint-`P₄` & obstruction verifiers**: `p4VertMask`, `checkPathP4Code`,
  `checkDisjointP4Codes`, `verifyEightNoDisjointStep`, `verifyEightNoDisjointStep_sound`.
- **Chunked filtered verification**: `checkFilteredChunk`, `checkFilteredSeed`,
  `checkFilteredGroups`, `forall_of_checkFilteredGroups`, `exists_disjoint_p4_of_eight_certs`.

## Formalization Notes: None.
-/

public section

namespace Papers.arxiv_2403_09456

open SimpleGraph

/-! ### 1. Precomputed `quads 8` and Prefix-Last Extension Bridge -/

section QuadsAndExtension

/-- Precomputed 6-bit-index tuples for `quads 8` (70 sorted 4-tuples). -/
@[expose] def quads8Lit : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1,2,3,10,11,19),  (1,2,4,10,12,20),  (1,2,5,10,13,21),  (1,2,6,10,14,22),  (1,2,7,10,15,23),
   (1,3,4,11,12,28),  (1,3,5,11,13,29),  (1,3,6,11,14,30),  (1,3,7,11,15,31),  (1,4,5,12,13,37),
   (1,4,6,12,14,38),  (1,4,7,12,15,39),  (1,5,6,13,14,46),  (1,5,7,13,15,47),  (1,6,7,14,15,55),
   (2,3,4,19,20,28),  (2,3,5,19,21,29),  (2,3,6,19,22,30),  (2,3,7,19,23,31),  (2,4,5,20,21,37),
   (2,4,6,20,22,38),  (2,4,7,20,23,39),  (2,5,6,21,22,46),  (2,5,7,21,23,47),  (2,6,7,22,23,55),
   (3,4,5,28,29,37),  (3,4,6,28,30,38),  (3,4,7,28,31,39),  (3,5,6,29,30,46),  (3,5,7,29,31,47),
   (3,6,7,30,31,55),  (4,5,6,37,38,46),  (4,5,7,37,39,47),  (4,6,7,38,39,55),  (5,6,7,46,47,55),
   (10,11,12,19,20,28),  (10,11,13,19,21,29),  (10,11,14,19,22,30),  (10,11,15,19,23,31),
   (10,12,13,20,21,37),  (10,12,14,20,22,38),  (10,12,15,20,23,39),  (10,13,14,21,22,46),
   (10,13,15,21,23,47),  (10,14,15,22,23,55),  (11,12,13,28,29,37),  (11,12,14,28,30,38),
   (11,12,15,28,31,39),  (11,13,14,29,30,46),  (11,13,15,29,31,47),  (11,14,15,30,31,55),
   (12,13,14,37,38,46),  (12,13,15,37,39,47),  (12,14,15,38,39,55),  (13,14,15,46,47,55),
   (19,20,21,28,29,37),  (19,20,22,28,30,38),  (19,20,23,28,31,39),  (19,21,22,29,30,46),
   (19,21,23,29,31,47),  (19,22,23,30,31,55),  (20,21,22,37,38,46),  (20,21,23,37,39,47),
   (20,22,23,38,39,55),  (21,22,23,46,47,55),  (28,29,30,37,38,46),  (28,29,31,37,39,47),
   (28,30,31,38,39,55),  (29,30,31,46,47,55),  (37,38,39,46,47,55)]

lemma quads8Lit_eq : quads8Lit = quadsIdx 8 := by decide

/-- Variant of `exists_iso_fastExtendMask` exposing that the isomorphism fixes `Fin.last k` and
extends `φ` on `Fin k`. -/
theorem exists_iso_fastExtendMask_last {k : ℕ} {G : SimpleGraph (Fin (k + 1))} {r : ℕ}
    (φ : truncGraph k G ≃g maskToGraph k r) :
    ∃ w ∈ List.range (2 ^ k), ∃ e : G ≃g maskToGraph (k + 1) (fastExtendMask k r w),
      e (Fin.last k) = Fin.last k ∧ ∀ i : Fin k, e i.castSucc = (φ i).castSucc := by
  classical
  let ψ := liftEquivPrefix k (k + 1) (Nat.le_succ k) φ.toEquiv
  let G' : SimpleGraph (Fin (k + 1)) := G.comap ψ.symm
  have htrunc : truncGraph k G' = maskToGraph k r := by
    ext i j
    change G.Adj (ψ.symm ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ k)⟩)
      (ψ.symm ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_succ k)⟩) ↔ (maskToGraph k r).Adj i j
    rw [liftEquivPrefix_symm_apply_lt (Nat.le_succ k) φ.toEquiv i,
      liftEquivPrefix_symm_apply_lt (Nat.le_succ k) φ.toEquiv j]
    exact φ.symm.map_rel_iff
  let w := nbrMask k G'
  have heq : G' = maskToGraph (k + 1) (fastExtendMask k r w) := by
    rw [maskToGraph_fastExtendMask, ← htrunc]
    exact extendGraph_eq_self G'
  let e : G ≃g maskToGraph (k + 1) (fastExtendMask k r w) :=
    ⟨ψ, fun {i j} ↦ by rw [← heq]; simp [G']⟩
  refine ⟨w, List.mem_range.mpr (nbrMask_lt G'), e, ?_, ?_⟩
  · exact liftEquivPrefix_apply_ge (Nat.le_succ k) φ.toEquiv (Fin.val_last k).ge
  · exact fun i ↦ liftEquivPrefix_apply_lt (Nat.le_succ k) φ.toEquiv i

end QuadsAndExtension

/-! ### 2. Degree Filter and Symmetry Normalization on `Fin 8` -/

section DegreeFilter

/-- Vertex degree of `i` (`i < n`) in bitmask graph `maskToGraph n m`. -/
@[expose] def maskDeg (n m i : ℕ) : ℕ :=
  (List.finRange n).countP fun j ↦ j.1 != i && m.testBit (pairIdx n i j.1)

/-- Degree of vertex `7` determined directly from neighborhood bitmask `w < 128`. -/
@[expose] def deg7OfW (w : ℕ) : ℕ :=
  (List.finRange 7).countP fun i ↦ w.testBit i.1

/-- Symmetry and connectivity filter on `(base, w)` for `n = 8`: all vertex degrees lie in
`[1, 6]` and at least 3 vertices in `{0..6}` have degree at least `deg(7)`. -/
@[expose] def maskEightFilter (base w : ℕ) : Bool :=
  let d7 := deg7OfW w
  if !(1 ≤ d7 && d7 ≤ 6) then false
  else
    let m := fastTopMask 7 base w
    (List.finRange 7).all (fun i ↦ let d := maskDeg 8 m i.1; 1 ≤ d && d ≤ 6) &&
      3 ≤ (List.finRange 7).countP (fun i ↦ decide (d7 ≤ maskDeg 8 m i.1))

lemma maskDeg_eq_degree {n m : ℕ} (i : Fin n) :
    maskDeg n m i.1 = (maskToGraph n m).degree i := by
  classical
  rw [maskDeg, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), degree]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_neighborFinset,
    maskToGraph_adj, Bool.and_eq_true, bne_iff_ne, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨hji, hbit⟩ ↦ ⟨Ne.symm hji, hbit⟩, fun ⟨hij, hbit⟩ ↦ ⟨Ne.symm hij, hbit⟩⟩

lemma deg7OfW_eq_degree_last (s w : ℕ) :
    deg7OfW w = (maskToGraph 8 (fastExtendMask 7 s w)).degree (Fin.last 7) := by
  classical
  rw [deg7OfW, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _), degree]
  refine Finset.card_bij (fun i _ ↦ i.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective 7 h) ?_
  · intro i hi
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hi
    rw [mem_neighborFinset, maskToGraph_fastExtendMask, extendGraph_adj]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, i.2, ↓reduceIte]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, hi⟩
  · intro j hj
    rw [mem_neighborFinset, maskToGraph_fastExtendMask, extendGraph_adj] at hj
    by_cases hjt : j.1 < 7
    · refine ⟨⟨j.1, hjt⟩, ?_, Fin.ext rfl⟩
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, hjt, ↓reduceIte] at hj
      exact hj.2
    · exfalso; simp [hjt] at hj

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.degree (e v) = G.degree v := by
  classical
  rw [degree, degree]
  refine Finset.card_bij (fun w _ ↦ e.symm w) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact (e.map_rel_iff).mp (by simpa [e.apply_symm_apply] using hw)
  · intro u hu
    rw [mem_neighborFinset] at hu
    refine ⟨e u, ?_, e.symm_apply_apply u⟩
    rw [mem_neighborFinset]
    exact (e.map_rel_iff).mpr hu

private lemma degree_bounds_of_connected {H : SimpleGraph (Fin 8)} [DecidableRel H.Adj]
    (hconn : H.Connected) (hconnC : Hᶜ.Connected) (v : Fin 8) :
    1 ≤ H.degree v ∧ H.degree v ≤ 6 := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨w⟩ := hconn v u
    cases w with
    | nil => exact absurd rfl huv
    | cons hadj _ =>
      exact Finset.card_pos.mpr ⟨_, (H.mem_neighborFinset v _).mpr hadj⟩
  · obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨w⟩ := hconnC v u
    cases w with
    | nil => exact absurd rfl huv
    | cons hadj _ =>
      rename_i x _
      have hne : x ≠ v := hadj.ne.symm
      have hn : ¬ H.Adj v x := ((H.compl_adj v x).mp hadj).2
      have hsub : H.neighborFinset v ⊆ (Finset.univ.erase v).erase x := by
        intro y hy
        rw [mem_neighborFinset] at hy
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨fun hyx ↦ hn (hyx ▸ hy), hy.ne.symm, Finset.mem_univ y⟩
      have hcard : ((Finset.univ.erase v).erase x).card = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ x⟩),
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      exact hcard ▸ Finset.card_le_card hsub

/-- Any normalized 8-vertex graph `H` extending `s ∈ seeds7` passes `maskEightFilter`. -/
theorem maskEightFilter_of_iso {H : SimpleGraph (Fin 8)} [DecidableRel H.Adj]
    (hconn : H.Connected) (hconnC : Hᶜ.Connected)
    (hmin : ∀ i : Fin 7, i = 4 ∨ i = 5 ∨ i = 6 → H.degree (Fin.last 7) ≤ H.degree i.castSucc)
    {s w : ℕ} {φ : truncGraph 7 H ≃g maskToGraph 7 s}
    {e : H ≃g maskToGraph 8 (fastExtendMask 7 s w)}
    (helast : e (Fin.last 7) = Fin.last 7)
    (hecast : ∀ i : Fin 7, e i.castSucc = (φ i).castSucc) :
    maskEightFilter (fastBaseMask 7 s) w = true := by
  classical
  have hbnd := degree_bounds_of_connected hconn hconnC
  let m := fastExtendMask 7 s w
  have hd7 : deg7OfW w = H.degree (Fin.last 7) := by
    rw [deg7OfW_eq_degree_last s w]
    change (maskToGraph 8 m).degree (Fin.last 7) = H.degree (Fin.last 7)
    have hdeg := iso_degree_eq e (Fin.last 7)
    rw [helast] at hdeg
    exact hdeg
  have hd7_bnd : 1 ≤ deg7OfW w ∧ deg7OfW w ≤ 6 := hd7 ▸ hbnd (Fin.last 7)
  dsimp only [maskEightFilter]
  simp only [hd7_bnd.1, hd7_bnd.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]
  change (∀ i : Fin 7, 1 ≤ maskDeg 8 m i.1 ∧ maskDeg 8 m i.1 ≤ 6) ∧
    3 ≤ (List.finRange 7).countP (fun i ↦ decide (deg7OfW w ≤ maskDeg 8 m i.1))
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hdeg : maskDeg 8 m i.1 = H.degree (e.symm i.castSucc) := by
      change maskDeg 8 m i.castSucc.1 = _
      rw [maskDeg_eq_degree (i := i.castSucc), ← iso_degree_eq e (e.symm i.castSucc),
        e.apply_symm_apply]
    exact hdeg ▸ hbnd _
  · let S : Finset (Fin 7) := {φ 4, φ 5, φ 6}
    have h45 : φ 4 ≠ φ 5 := fun h ↦ absurd (φ.injective h) (by decide)
    have h46 : φ 4 ≠ φ 6 := fun h ↦ absurd (φ.injective h) (by decide)
    have h56 : φ 5 ≠ φ 6 := fun h ↦ absurd (φ.injective h) (by decide)
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h45, h46]),
        Finset.card_insert_of_notMem (by simp [h56]), Finset.card_singleton]
    have hsub : S ⊆ ((List.finRange 7).filter
        fun i ↦ decide (deg7OfW w ≤ maskDeg 8 m i.1)).toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      have hdeg_of (k : Fin 7) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
          deg7OfW w ≤ maskDeg 8 m (φ k).1 := by
        change deg7OfW w ≤ maskDeg 8 m (φ k).castSucc.1
        rw [hd7, maskDeg_eq_degree (i := (φ k).castSucc), ← hecast k, iso_degree_eq e k.castSucc]
        exact hmin k hk
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hdeg_of 4 (Or.inl rfl)
      · exact hdeg_of 5 (Or.inr (Or.inl rfl))
      · exact hdeg_of 6 (Or.inr (Or.inr rfl))
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
    exact hScard ▸ Finset.card_le_card hsub

/-- Normalize an 8-vertex graph `G` with an induced `P₄` onto `Fin 8` so `0..3` induce `P₄` and
vertex `7` minimizes degree among `{4, 5, 6, 7}`. -/
theorem exists_equiv_min_deg_p4 {V : Type} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 8) (p : pathGraph 4 ↪g G) :
    ∃ G₀ : SimpleGraph (Fin 8), Nonempty (G ≃g G₀) ∧
      G₀.comap (Fin.castLE (by omega : 4 ≤ 8)) = pathGraph 4 ∧
      ∀ [DecidableRel G₀.Adj], ∀ i : Fin 7, i = 4 ∨ i = 5 ∨ i = 6 →
        G₀.degree (Fin.last 7) ≤ G₀.degree i.castSucc := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_embedding (by omega : 4 ≤ 8) hcard p.toEmbedding
  let T : Finset (Fin 8) := {4, 5, 6, 7}
  obtain ⟨m₀, hm₀T, hm₀⟩ := Finset.exists_min_image T (fun k ↦ G.degree (e₀ k)) ⟨4, by simp [T]⟩
  let σ : Fin 8 ≃ Fin 8 := Equiv.swap m₀ (Fin.last 7)
  let e : Fin 8 ≃ V := σ.trans e₀
  have hσ4 (i : Fin 4) : σ ⟨i.1, by omega⟩ = ⟨i.1, by omega⟩ := by
    have h1 : (⟨i.1, by omega⟩ : Fin 8) ≠ m₀ := fun h ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm₀T
      rcases hm₀T with rfl | rfl | rfl | rfl <;>
        exact absurd (congrArg Fin.val h) (by dsimp; omega)
    have h2 : (⟨i.1, by omega⟩ : Fin 8) ≠ Fin.last 7 := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  let G₀ : SimpleGraph (Fin 8) := G.comap e
  let iso0 : G₀ ≃g G := ⟨e, fun {u v} ↦ Iff.rfl⟩
  have hpref : G₀.comap (Fin.castLE (by omega : 4 ≤ 8)) = pathGraph 4 := by
    ext i j
    change G.Adj (e₀ (σ ⟨i.1, by omega⟩)) (e₀ (σ ⟨j.1, by omega⟩)) ↔ (pathGraph 4).Adj i j
    rw [hσ4 i, hσ4 j, he₀ i, he₀ j]
    exact p.map_adj_iff
  refine ⟨G₀, ⟨iso0.symm⟩, hpref, ?_⟩
  intro inst i hi
  have hL : G₀.degree (Fin.last 7) = G.degree (e (Fin.last 7)) :=
    (iso_degree_eq iso0 (Fin.last 7)).symm
  have hR : G₀.degree i.castSucc = G.degree (e i.castSucc) :=
    (iso_degree_eq iso0 i.castSucc).symm
  rw [hL, hR]
  change G.degree (e₀ (σ (Fin.last 7))) ≤ G.degree (e₀ (σ i.castSucc))
  rw [show σ (Fin.last 7) = m₀ from Equiv.swap_apply_right m₀ (Fin.last 7)]
  refine hm₀ (σ i.castSucc) ?_
  have hiT : i.castSucc ∈ T := by rcases hi with rfl | rfl | rfl <;> simp [T]
  have h7T : Fin.last 7 ∈ T := by simp [T]
  dsimp only [σ]
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

end DegreeFilter

/-! ### 3. Disjoint-`P₄` Verifiers and Order-8 Step Checkers -/

section DisjointP4Checkers

/-- 8-bit vertex-membership mask of the 4 vertices packed in 12-bit code `q`. -/
@[expose] def p4VertMask (q : ℕ) : ℕ :=
  (1 <<< (q &&& 7)) ||| (1 <<< ((q >>> 3) &&& 7)) |||
    (1 <<< ((q >>> 6) &&& 7)) ||| (1 <<< ((q >>> 9) &&& 7))

/-- Verify a packed 12-bit path-ordered 4-tuple `(a, b, c, d)` induces `P₄` in `maskToGraph n m`.
-/
@[expose] def checkPathP4Code (n m q : ℕ) : Bool :=
  let a := q &&& 7
  let b := (q >>> 3) &&& 7
  let c := (q >>> 6) &&& 7
  let d := (q >>> 9) &&& 7
  a < n && b < n && c < n && d < n &&
    (a != b && m.testBit (pairIdx n a b)) &&
    (b != c && m.testBit (pairIdx n b c)) &&
    (c != d && m.testBit (pairIdx n c d)) &&
    !(a != c && m.testBit (pairIdx n a c)) &&
    !(a != d && m.testBit (pairIdx n a d)) &&
    !(b != d && m.testBit (pairIdx n b d))

/-- Verify a packed 24-bit code encodes two vertex-disjoint induced `P₄`s in `maskToGraph n m`. -/
@[expose] def checkDisjointP4Codes (n m pq : ℕ) : Bool :=
  let q1 := pq &&& 4095
  let q2 := (pq >>> 12) &&& 4095
  (p4VertMask q1 &&& p4VertMask q2 == 0) &&
    checkPathP4Code n m q1 && checkPathP4Code n m q2

private lemma testBit_one_shiftLeft_eq (x : ℕ) : (1 <<< x).testBit x = true := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp

private lemma adj_of_maskBits {n m x y : ℕ} (hx : x < n) (hy : y < n)
    (hne : (x != y) = true) (hbit : m.testBit (pairIdx n x y) = true) :
    (maskToGraph n m).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
  (maskToGraph_adj n m ⟨x, hx⟩ ⟨y, hy⟩).mpr
    ⟨fun h ↦ (bne_iff_ne.mp hne) (congrArg Fin.val h), hbit⟩

private lemma nadj_of_maskBits {n m x y : ℕ} (hx : x < n) (hy : y < n)
    (hxy : ((x != y) = false ∨ m.testBit (pairIdx n x y) = false)) :
    ¬ (maskToGraph n m).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  intro hadj
  have h := (maskToGraph_adj n m ⟨x, hx⟩ ⟨y, hy⟩).mp hadj
  rcases hxy with hne | hbit
  · simp only [bne, beq_iff_eq, Bool.not_eq_false'] at hne
    exact h.1 (Fin.ext hne)
  · rw [h.2] at hbit; exact Bool.noConfusion hbit

private lemma p4Embedding_of_checkPathP4Code {n m q : ℕ} (h : checkPathP4Code n m q = true) :
    ∃ p : pathGraph 4 ↪g maskToGraph n m,
      ∀ i : Fin 4, (p4VertMask q).testBit (p i).1 = true := by
  dsimp only [checkPathP4Code] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, ⟨hab1, hab2⟩⟩, ⟨hbc1, hbc2⟩⟩, ⟨hcd1, hcd2⟩⟩,
    hnac⟩, hnad⟩, hnbd⟩
  let p := pathGraphFourEmbedding (adj_of_maskBits ha hb hab1 hab2)
    (adj_of_maskBits hb hc hbc1 hbc2) (adj_of_maskBits hc hd hcd1 hcd2)
    (nadj_of_maskBits ha hc hnac) (nadj_of_maskBits ha hd hnad) (nadj_of_maskBits hb hd hnbd)
  refine ⟨p, fun i ↦ ?_⟩
  dsimp only [p4VertMask]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  fin_cases i
  · exact Or.inl (Or.inl (Or.inl (testBit_one_shiftLeft_eq _)))
  · exact Or.inl (Or.inl (Or.inr (testBit_one_shiftLeft_eq _)))
  · exact Or.inl (Or.inr (testBit_one_shiftLeft_eq _))
  · exact Or.inr (testBit_one_shiftLeft_eq _)

theorem exists_disjoint_p4_of_checkDisjointP4Codes {n m pq : ℕ}
    (h : checkDisjointP4Codes n m pq = true) :
    ∃ p q : pathGraph 4 ↪g maskToGraph n m, Disjoint (Set.range p) (Set.range q) := by
  dsimp only [checkDisjointP4Codes] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hmask, hq1⟩, hq2⟩
  obtain ⟨p, hp⟩ := p4Embedding_of_checkPathP4Code hq1
  obtain ⟨q, hq⟩ := p4Embedding_of_checkPathP4Code hq2
  refine ⟨p, q, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have h1 := hp i
  have h2 := hj ▸ hq j
  have h0 : (p4VertMask (pq &&& 4095) &&& p4VertMask ((pq >>> 12) &&& 4095)).testBit (p i).1 =
      false := by
    rw [hmask, Nat.zero_testBit]
  rw [Nat.testBit_and, h1, h2] at h0
  exact absurd h0 (by decide)

/-- Verify one surviving 8-vertex extension: edge-apex (tag 0), non-minimal vertex (tag 1),
or two vertex-disjoint induced `P₄`s (tag 2). -/
@[expose] def verifyEightNoDisjointStep (m cert : ℕ) : Bool :=
  let tag := cert &&& 3
  if tag == 0 then checkApexEdge 8 quads8Lit m (cert >>> 2)
  else if tag == 1 then checkBadVertex4Code 8 m (cert >>> 2)
  else if tag == 2 then checkDisjointP4Codes 8 m (cert >>> 2)
  else false

theorem verifyEightNoDisjointStep_sound {m cert : ℕ}
    (h : verifyEightNoDisjointStep m cert = true)
    (hforb : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) (maskToGraph 8 m)) :
    ∃ p q : pathGraph 4 ↪g maskToGraph 8 m, Disjoint (Set.range p) (Set.range q) := by
  dsimp only [verifyEightNoDisjointStep] at h
  split_ifs at h with h0 h1 h2
  · exact absurd (isEdgeApexCograph_of_checkApexEdge quads8Lit_eq h)
      fun hea ↦ hforb.not_mem ((edgeApexClass_cographClass_iff _).mpr hea)
  · exact absurd hforb (not_isForbidden_of_checkBadVertex4Code h)
  · exact exists_disjoint_p4_of_checkDisjointP4Codes h

/-- Run `p` across `n` consecutive values starting at `w`, consuming a certificate whenever
`maskEightFilter base w = true`. -/
@[expose] def checkFilteredChunk (base : ℕ) (p : ℕ → ℕ → Bool) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | _, 0, cs => some cs
  | w, n + 1, cs =>
    if maskEightFilter base w then
      match cs with
      | [] => none
      | c :: cs' =>
        if p (fastTopMask 7 base w) c then checkFilteredChunk base p (w + 1) n cs'
        else none
    else checkFilteredChunk base p (w + 1) n cs

/-- Verify a single order-7 seed `s` across `0..127` in four 32-element chunks. -/
@[expose] def checkFilteredSeed (s : ℕ) (p : ℕ → ℕ → Bool) (cs : List ℕ) : Bool :=
  let base := fastBaseMask 7 s
  let r0 := checkFilteredChunk base p 0 32 cs
  let r1 := r0.bind (checkFilteredChunk base p 32 32)
  let r2 := r1.bind (checkFilteredChunk base p 64 32)
  let r3 := r2.bind (checkFilteredChunk base p 96 32)
  r3.isSome

/-- Verify a batch of order-7 seeds paired with their filtered certificate lists. -/
@[expose] def checkFilteredGroups (p : ℕ → ℕ → Bool) : List ℕ → List (List ℕ) → Bool
  | [], [] => true
  | s :: ss, cs :: css => checkFilteredSeed s p cs && checkFilteredGroups p ss css
  | _, _ => false

private lemma forall_of_checkFilteredChunk {s : ℕ} {p : ℕ → ℕ → Bool} {w0 n : ℕ}
    {cs : List ℕ} (h : (checkFilteredChunk (fastBaseMask 7 s) p w0 n cs).isSome = true)
    {w : ℕ} (hlo : w0 ≤ w) (hhi : w < w0 + n)
    (hfilt : maskEightFilter (fastBaseMask 7 s) w = true) :
    ∃ c, p (fastExtendMask 7 s w) c = true := by
  induction n generalizing w0 cs with
  | zero => omega
  | succ n ih =>
    dsimp only [checkFilteredChunk] at h
    split_ifs at h with hf
    · cases cs with
      | nil => simp at h
      | cons c cs' =>
        dsimp only at h
        split_ifs at h with hp
        · rcases eq_or_lt_of_le hlo with rfl | hgt
          · exact ⟨c, by simpa only [fastTopMask_fastBaseMask] using hp⟩
          · exact ih h hgt (by omega)
        · simp at h
    · rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact absurd hfilt hf
      · exact ih h hgt (by omega)

/-- Soundness of `checkFilteredGroups`: every surviving `(s, w)` (`s ∈ ss`, `w < 128`) passes `p`
for some certificate `c`. -/
theorem forall_of_checkFilteredGroups {p : ℕ → ℕ → Bool} {ss : List ℕ} {css : List (List ℕ)}
    (h : checkFilteredGroups p ss css = true) :
    ∀ s ∈ ss, ∀ w < 128, maskEightFilter (fastBaseMask 7 s) w = true →
      ∃ c, p (fastExtendMask 7 s w) c = true := by
  induction ss generalizing css with
  | nil => intro s hs; cases hs
  | cons s ss ih =>
    cases css with
    | nil => simp [checkFilteredGroups] at h
    | cons cs css' =>
      dsimp only [checkFilteredGroups] at h
      rw [Bool.and_eq_true] at h
      intro s' hs' w hw hfilt
      rcases List.mem_cons.mp hs' with rfl | hmem
      · have hs0 := h.1
        dsimp only [checkFilteredSeed] at hs0
        cases h0 : checkFilteredChunk (fastBaseMask 7 s') p 0 32 cs with
        | none => simp [h0] at hs0
        | some r0 =>
          cases h1 : checkFilteredChunk (fastBaseMask 7 s') p 32 32 r0 with
          | none => simp [h0, h1] at hs0
          | some r1 =>
            cases h2 : checkFilteredChunk (fastBaseMask 7 s') p 64 32 r1 with
            | none => simp [h0, h1, h2] at hs0
            | some r2 =>
              cases h3 : checkFilteredChunk (fastBaseMask 7 s') p 96 32 r2 with
              | none => simp [h0, h1, h2, h3] at hs0
              | some r3 =>
                rcases (by omega :
                    w < 32 ∨ (32 ≤ w ∧ w < 64) ∨ (64 ≤ w ∧ w < 96) ∨ (96 ≤ w ∧ w < 128))
                  with hlt | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
                · exact forall_of_checkFilteredChunk (by rw [h0]; rfl) (Nat.zero_le w) hlt hfilt
                · exact forall_of_checkFilteredChunk (by rw [h1]; rfl) hlo hhi hfilt
                · exact forall_of_checkFilteredChunk (by rw [h2]; rfl) hlo hhi hfilt
                · exact forall_of_checkFilteredChunk (by rw [h3]; rfl) hlo hhi hfilt
      · exact ih h.2 s' hmem w hw hfilt

/-- Master reduction for `n = 8`: given certificate coverage of `seeds7`, every 8-vertex minimal
forbidden induced subgraph for `EdgeApexClass CographClass` contains two vertex-disjoint `P₄`s. -/
theorem exists_disjoint_p4_of_eight_certs
    (hcerts : ∀ s ∈ seeds7, ∀ w < 128, maskEightFilter (fastBaseMask 7 s) w = true →
      ∃ c, verifyEightNoDisjointStep (fastExtendMask 7 s w) c = true)
    {V : Type} {G : SimpleGraph V}
    (hG : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G) (hcard : Nat.card V = 8) :
    ∃ p q : pathGraph 4 ↪g G, Disjoint (Set.range p) (Set.range q) := by
  classical
  by_cases hdisc : ¬ G.Connected ∨ ¬ Gᶜ.Connected
  · exact (disjoint_p4_and_natCard_eq_eight_of_not_connected_or_compl hG hdisc).1
  · push Not at hdisc
    have _ : Finite V := finite_of_isForbiddenInducedSubgraph_edgeApexCograph hG
    obtain ⟨p₀⟩ := not_isCograph_iff.mp fun hc ↦
      hG.not_mem ((edgeApexClass_cographClass_iff G).mpr (isEdgeApexCograph_of_isCograph hc))
    obtain ⟨G₀, ⟨hiso⟩, hpref, hmin⟩ := exists_equiv_min_deg_p4 hcard p₀
    have hG₀ : IsForbiddenInducedSubgraph (EdgeApexClass CographClass) G₀ :=
      (isHereditaryGraphClass_edgeApexClass_cographClass.isGraphClass.isForbiddenInducedSubgraph_iff
        hiso).mp hG
    have hconn0 : G₀.Connected := (Iso.connected_iff hiso).mp hdisc.1
    have hconn0C : G₀ᶜ.Connected := (Iso.connected_iff hiso.compl).mp hdisc.2
    obtain ⟨s, hs, ⟨φ⟩⟩ := exists_iso_seed7_of_prefix_p4 (isEdgeApexCograph_truncGraph hG₀)
      (comap_truncGraph_eq_pathGraph (by omega : 4 ≤ 7) hpref)
    obtain ⟨w, hw, e, helast, hecast⟩ := exists_iso_fastExtendMask_last φ
    have hfilt := maskEightFilter_of_iso hconn0 hconn0C (hmin ·) helast hecast
    obtain ⟨c, hc⟩ := hcerts s hs w (List.mem_range.mp hw) hfilt
    have hforb_m : IsForbiddenInducedSubgraph (EdgeApexClass CographClass)
        (maskToGraph 8 (fastExtendMask 7 s w)) :=
      (isHereditaryGraphClass_edgeApexClass_cographClass.isGraphClass.isForbiddenInducedSubgraph_iff
        e).mp hG₀
    obtain ⟨p, q, hdisj⟩ := verifyEightNoDisjointStep_sound hc hforb_m
    let tr := (hiso.trans e).symm
    let trEmb : maskToGraph 8 (fastExtendMask 7 s w) ↪g G :=
      { toFun := fun x ↦ tr x, inj' := tr.injective, map_rel_iff' := tr.map_rel_iff }
    refine ⟨trEmb.comp p, trEmb.comp q, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨i, hi⟩ ⟨j, hj⟩
    have heq := tr.injective (hi.trans hj.symm)
    exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, heq.symm⟩

end DisjointP4Checkers

end Papers.arxiv_2403_09456
