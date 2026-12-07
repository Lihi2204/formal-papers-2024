module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Maria Montanucci, Ferdinando
   Zullo, "The Geometry of Codes for Random Access in DNA Storage", arXiv:2411.08924 (v2),
   https://arxiv.org/abs/2411.08924v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2411_08924.RateHalfBasic

import Mathlib.Algebra.CharP.Two

/-!
# Directed Graph Characterization and Fundamental Recovery Recursion for $\mathcal{G}_k$

Directed-graph characterization of recovery of $E_1$ over $\mathbb{F}_2$ (Figure 2,
`main.tex:975-1020`), red-path avoidance counting, and the recursion for
$\beta_F(\mathcal{G}_k, s)$ (Proposition 5.6, `main.tex:959-1035`) from
Section 5 of *The Geometry of Codes for Random Access in DNA Storage*
(`arXiv:2411.08924v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_08924

section RecE1Graph

/-- The vertex set $\mathcal{G}_k \setminus \{E_1\}$ of the directed graph $G_k$ for recovering
$E_1$, represented as indices in $\mathrm{Fin}(2k)$. -/
def recE1Vertices (k : ℕ) : Finset (Fin (2 * k)) :=
  if hk : 0 < k then Finset.univ.erase (fundIdx ⟨0, hk⟩) else ∅
theorem recE1Vertices_def (k : ℕ) :
    recE1Vertices k = if hk : 0 < k then Finset.univ.erase (fundIdx ⟨0, hk⟩) else ∅ := by rfl
theorem recE1Vertices_of_pos {k : ℕ} (hk : 0 < k) :
    recE1Vertices k = Finset.univ.erase (fundIdx ⟨0, hk⟩) := by simp [recE1Vertices_def, hk]
@[simp] theorem mem_recE1Vertices_iff {k : ℕ} (hk : 0 < k) (j : Fin (2 * k)) :
    j ∈ recE1Vertices k ↔ j ≠ fundIdx ⟨0, hk⟩ := by
  rw [recE1Vertices_of_pos hk, Finset.mem_erase, and_iff_left (Finset.mem_univ j)]
theorem card_recE1Vertices {k : ℕ} (hk : 0 < k) : (recE1Vertices k).card = 2 * k - 1 := by
  rw [recE1Vertices_of_pos hk, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- Outgoing blue directed edges in $G_k$: for each $0 \le i < k - 1$, $E_{i+1, i+2}$ has blue
edges to $E_{i+2}$ and to the next cyclic sum vertex. -/
def recE1BlueEdge (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  ∃ (i : Fin k) (h : i.val + 1 < k),
    u = cycIdx i ∧ (v = fundIdx ⟨i.val + 1, h⟩ ∨ v = cycIdx ⟨i.val + 1, h⟩)
theorem recE1BlueEdge_def (k : ℕ) (u v : Fin (2 * k)) :
    recE1BlueEdge k u v ↔ ∃ (i : Fin k) (h : i.val + 1 < k),
      u = cycIdx i ∧ (v = fundIdx ⟨i.val + 1, h⟩ ∨ v = cycIdx ⟨i.val + 1, h⟩) := by rfl

/-- Outgoing red directed edges in $G_k$: for each $1 \le i < k$, the $i$-th cyclic sum vertex
has red edges to $E_{i+1}$ and to the preceding cyclic sum vertex. -/
def recE1RedEdge (k : ℕ) (u v : Fin (2 * k)) : Prop :=
  ∃ (i : Fin k) (_ : 1 ≤ i.val), u = cycIdx i ∧ (v = fundIdx i ∨ v = cycIdx ⟨i.val - 1, by omega⟩)
theorem recE1RedEdge_def (k : ℕ) (u v : Fin (2 * k)) :
    recE1RedEdge k u v ↔ ∃ (i : Fin k) (_ : 1 ≤ i.val),
      u = cycIdx i ∧ (v = fundIdx i ∨ v = cycIdx ⟨i.val - 1, by omega⟩) := by rfl

@[simp] theorem not_recE1BlueEdge_fundIdx_left {k : ℕ} (i : Fin k) (v : Fin (2 * k)) :
    ¬recE1BlueEdge k (fundIdx i) v := by
  rw [recE1BlueEdge_def]; rintro ⟨r, _, hEq, _⟩; exact fundIdx_ne_cycIdx i r hEq
@[simp] theorem not_recE1RedEdge_fundIdx_left {k : ℕ} (i : Fin k) (v : Fin (2 * k)) :
    ¬recE1RedEdge k (fundIdx i) v := by
  rw [recE1RedEdge_def]; rintro ⟨r, _, hEq, _⟩; exact fundIdx_ne_cycIdx i r hEq

/-- Existence of a directed blue path from $u$ to $v$ inside a vertex subset $V$. -/
def RecE1BluePath (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) : Prop :=
  u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1BlueEdge k x y) u v
theorem recE1BluePath_def (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) :
    RecE1BluePath k V u v ↔ u ∈ V ∧ v ∈ V ∧
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1BlueEdge k x y) u v := by rfl

/-- Existence of a directed red path from $u$ to $v$ inside a vertex subset $V$. -/
def RecE1RedPath (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) : Prop :=
  u ∈ V ∧ v ∈ V ∧ Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1RedEdge k x y) u v
theorem recE1RedPath_def (k : ℕ) (V : Finset (Fin (2 * k))) (u v : Fin (2 * k)) :
    RecE1RedPath k V u v ↔ u ∈ V ∧ v ∈ V ∧
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1RedEdge k x y) u v := by rfl

private lemma reflTransGen_blue_steps {k : ℕ} (hk : 0 < k) (V : Finset (Fin (2 * k))) :
    ∀ (d : ℕ) (hd : d < k), (∀ r : Fin k, r.val ≤ d → cycIdx r ∈ V) →
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1BlueEdge k x y)
        (cycIdx ⟨0, hk⟩) (cycIdx ⟨d, hd⟩)
  | 0, _, _ => .refl
  | d + 1, h, hall =>
      (reflTransGen_blue_steps hk V d (by omega) fun r hr ↦ hall r (by omega)).tail
        ⟨hall ⟨d, by omega⟩ (by dsimp; omega), hall ⟨d + 1, h⟩ (by dsimp; omega),
          ⟨⟨d, by omega⟩, h, rfl, Or.inr rfl⟩⟩

/-- A blue path in $V$ from $E_{1,2}$ reaches $E_{m+1}$ ($m \ge 1$) if and only if $E_{m+1} \in V$
and $E_{1,2}, \dots, E_{m, m+1} \in V$. -/
theorem recE1BluePath_cycIdx_zero_fundIdx_iff {k : ℕ} (hk : 0 < k) (V : Finset (Fin (2 * k)))
    {m : Fin k} (hm : 1 ≤ m.val) :
    RecE1BluePath k V (cycIdx ⟨0, hk⟩) (fundIdx m) ↔
      fundIdx m ∈ V ∧ ∀ r : Fin k, r.val < m.val → cycIdx r ∈ V := by
  rw [recE1BluePath_def]; refine ⟨fun ⟨hc0, hfm, hp⟩ ↦ ?_, fun ⟨hfm, hall⟩ ↦ ?_⟩
  · have haux : ∀ w, Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1BlueEdge k x y)
        (cycIdx ⟨0, hk⟩) w →
        (∃ b : Fin k, w = cycIdx b ∧ ∀ r : Fin k, r.val ≤ b.val → cycIdx r ∈ V) ∨
          (∃ m' : Fin k, w = fundIdx m' ∧ ∀ r : Fin k, r.val < m'.val → cycIdx r ∈ V) := by
      intro w hpw; induction hpw with
      | refl => exact Or.inl ⟨⟨0, hk⟩, rfl, fun r hr ↦ by
          rw [show r = ⟨0, hk⟩ from Fin.ext (by dsimp at hr ⊢; omega)]; exact hc0⟩
      | @tail x y _ hstep ih =>
        rcases hstep with ⟨_, hyV, hblue⟩; rcases ih with ⟨b, rfl, hprev⟩ | ⟨m', rfl, _⟩
        · rcases hblue with ⟨i, hi, hbi, rfl | rfl⟩
          · obtain rfl := cycIdx_injective hbi
            exact Or.inr ⟨⟨b.val + 1, hi⟩, rfl, fun r hr ↦ hprev r (by dsimp at hr; omega)⟩
          · obtain rfl := cycIdx_injective hbi
            refine Or.inl ⟨⟨b.val + 1, hi⟩, rfl, fun r hr ↦ ?_⟩
            by_cases hlt : r.val ≤ b.val
            · exact hprev r hlt
            · exact (show r = ⟨b.val + 1, hi⟩ from Fin.ext (by dsimp at hr ⊢; omega)) ▸ hyV
        · exact absurd hblue (not_recE1BlueEdge_fundIdx_left m' y)
    rcases haux _ hp with ⟨b, hEq, _⟩ | ⟨m', hEq, hall⟩
    · exact absurd hEq (fundIdx_ne_cycIdx m b)
    · obtain rfl := fundIdx_injective hEq; exact ⟨hfm, hall⟩
  · refine ⟨hall ⟨0, hk⟩ hm, hfm, (reflTransGen_blue_steps hk V (m.val - 1) (by omega)
      fun r hr ↦ hall r (by omega)).tail ⟨hall ⟨m.val - 1, by omega⟩ (by dsimp; omega), hfm,
        ⟨⟨m.val - 1, by omega⟩, by dsimp; omega, rfl,
          Or.inl (congr_arg fundIdx (Fin.ext (by dsimp; omega)))⟩⟩⟩

private lemma reflTransGen_red_steps {k : ℕ} (hk : 0 < k) (V : Finset (Fin (2 * k))) :
    ∀ (d : ℕ) (_ : d ≤ k - 1), (∀ r : Fin k, k - 1 - d ≤ r.val → cycIdx r ∈ V) →
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1RedEdge k x y)
        (cycIdx ⟨k - 1, by omega⟩) (cycIdx ⟨k - 1 - d, by omega⟩)
  | 0, _, _ => by rw [show (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ from rfl]
  | d + 1, h, hall =>
      (reflTransGen_red_steps hk V d (by omega) fun r hr ↦ hall r (by omega)).tail
        ⟨hall ⟨k - 1 - d, by omega⟩ (by dsimp; omega),
          hall ⟨k - 1 - (d + 1), by omega⟩ (by dsimp; omega),
          ⟨⟨k - 1 - d, by omega⟩, by dsimp; omega, rfl,
            Or.inr (congr_arg cycIdx (Fin.ext (by dsimp; omega)))⟩⟩

/-- A red path in $V$ from $E_{k,1}$ reaches $E_{m+1}$ ($m \ge 1$) if and only if $E_{m+1} \in V$
and $E_{m+1, m+2}, \dots, E_{k, 1} \in V$. -/
theorem recE1RedPath_cycIdx_last_fundIdx_iff {k : ℕ} (hk : 0 < k) (V : Finset (Fin (2 * k)))
    {m : Fin k} (hm : 1 ≤ m.val) :
    RecE1RedPath k V (cycIdx ⟨k - 1, by omega⟩) (fundIdx m) ↔
      fundIdx m ∈ V ∧ ∀ r : Fin k, m.val ≤ r.val → cycIdx r ∈ V := by
  rw [recE1RedPath_def]; refine ⟨fun ⟨hcl, hfm, hp⟩ ↦ ?_, fun ⟨hfm, hall⟩ ↦ ?_⟩
  · have haux : ∀ w, Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ recE1RedEdge k x y)
        (cycIdx ⟨k - 1, by omega⟩) w →
        (∃ b : Fin k, w = cycIdx b ∧ ∀ r : Fin k, b.val ≤ r.val → cycIdx r ∈ V) ∨
          (∃ m' : Fin k, w = fundIdx m' ∧ ∀ r : Fin k, m'.val ≤ r.val → cycIdx r ∈ V) := by
      intro w hpw; induction hpw with
      | refl => exact Or.inl ⟨⟨k - 1, by omega⟩, rfl, fun r hr ↦ by
          rw [show r = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp at hr ⊢; omega)]; exact hcl⟩
      | @tail x y _ hstep ih =>
        rcases hstep with ⟨_, hyV, hred⟩; rcases ih with ⟨b, rfl, hprev⟩ | ⟨m', rfl, _⟩
        · rcases hred with ⟨i, _, hbi, rfl | rfl⟩
          · obtain rfl := cycIdx_injective hbi; exact Or.inr ⟨b, rfl, hprev⟩
          · obtain rfl := cycIdx_injective hbi
            refine Or.inl ⟨⟨b.val - 1, by omega⟩, rfl, fun r hr ↦ ?_⟩
            by_cases hge : b.val ≤ r.val
            · exact hprev r hge
            · exact (show r = ⟨b.val - 1, by omega⟩ from Fin.ext (by dsimp at hr ⊢; omega)) ▸ hyV
        · exact absurd hred (not_recE1RedEdge_fundIdx_left m' y)
    rcases haux _ hp with ⟨b, hEq, _⟩ | ⟨m', hEq, hall⟩
    · exact absurd hEq (fundIdx_ne_cycIdx m b)
    · obtain rfl := fundIdx_injective hEq; exact ⟨hfm, hall⟩
  · have hpre := reflTransGen_red_steps hk V (k - 1 - m.val) (by omega)
      fun r hr ↦ hall r (by omega)
    rw [show (⟨k - 1 - (k - 1 - m.val), by omega⟩ : Fin k) = m from Fin.ext (by dsimp; omega)]
      at hpre
    exact ⟨hall ⟨k - 1, by omega⟩ (by dsimp; omega), hfm,
      hpre.tail ⟨hall m le_rfl, hfm, ⟨m, hm, rfl, Or.inl rfl⟩⟩⟩

private lemma subset_sum_rateHalfVec_apply {k : ℕ} (hk2 : 2 ≤ k)
    (A B : Finset (Fin k)) (c : Fin k) :
    (∑ j ∈ A.image fundIdx ∪ B.image cycIdx, rateHalfVec (ZMod 2) k j) c =
      (if c ∈ A then 1 else 0) +
        ((if c ∈ B then 1 else 0) + (if cyclicPred c ∈ B then 1 else 0)) := by
  have hdisj : Disjoint (A.image fundIdx) (B.image cycIdx) := Finset.disjoint_left.mpr fun x hA hB ↦
    by rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
       rcases Finset.mem_image.mp hB with ⟨r, _, hEq⟩; exact cycIdx_ne_fundIdx r i hEq
  rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ fundIdx_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ cycIdx_injective h)]
  simp only [rateHalfVec_fundIdx, rateHalfVec_cycIdx hk2, Finset.sum_add_distrib, Finset.sum_apply,
    Pi.add_apply, Pi.single_apply]
  have hsum (P : Fin k → Prop) [DecidablePred P] (X : Finset (Fin k))
      (hU : ∃! i, P i) (i₀ : Fin k) (hi₀ : P i₀) :
      (∑ r ∈ X, if P r then (1 : ZMod 2) else 0) = if i₀ ∈ X then 1 else 0 := by
    split_ifs with h
    · rw [Finset.sum_eq_single i₀ (fun r _ hr ↦ ite_eq_right_iff.mpr fun hPr ↦
          absurd (hU.unique hPr hi₀) hr) (absurd h), ite_eq_left_iff.mpr fun hn ↦ absurd hi₀ hn]
    · exact Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun hPr ↦
        absurd (hU.unique hPr hi₀ ▸ hr) h
  rw [hsum (fun i ↦ c = i) A ⟨c, rfl, fun _ h ↦ h.symm⟩ c rfl,
    hsum (fun r ↦ c = r) B ⟨c, rfl, fun _ h ↦ h.symm⟩ c rfl,
    hsum (fun r ↦ c = cyclicSucc r) B ⟨cyclicPred c, (cyclicSucc_cyclicPred c).symm,
      fun r hr ↦ by rw [hr, cyclicPred_cyclicSucc]⟩ (cyclicPred c) (cyclicSucc_cyclicPred c).symm]

private lemma cyclicPred_zero_eq {k : ℕ} (hk : 0 < k) :
    cyclicPred (⟨0, hk⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : k - 1 < k)])
private lemma cyclicPred_of_pos {k : ℕ} (c : Fin k) (hc : 1 ≤ c.val) :
    cyclicPred c = ⟨c.val - 1, by omega⟩ :=
  Fin.ext (by simp only [val_cyclicPred]; rw [show c.val + (k - 1) = (c.val - 1) + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
private lemma ite_add_ite_eq_one_zmod2 {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then (1 : ZMod 2) else 0) + (if Q then 1 else 0) = 1 → (P ∧ ¬Q) ∨ (¬P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp only [hP, hQ, ↓reduceIte] <;> decide
private lemma zmod2_three_ite_eq_zero {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] :
    (P ↔ (Q ↔ ¬R)) →
      (if P then (1 : ZMod 2) else 0) + ((if Q then 1 else 0) + (if R then 1 else 0)) = 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
    simp only [hP, hQ, hR, ↓reduceIte] <;> decide

private abbrev AvoidsE1 (k : ℕ) (hk : 0 < k) (S : Finset (Fin (2 * k))) : Prop :=
  fundIdx ⟨0, hk⟩ ∉ S ∧
    (∀ m : Fin k, 1 ≤ m.val → ¬(fundIdx m ∈ S ∧ ∀ r : Fin k, r.val < m.val → cycIdx r ∈ S)) ∧
    (∀ m : Fin k, 1 ≤ m.val → ¬(fundIdx m ∈ S ∧ ∀ r : Fin k, m.val ≤ r.val → cycIdx r ∈ S))

private lemma path_mem_powerset_sum_eq_e0 {k : ℕ} (hk2 : 2 ≤ k) {S : Finset (Fin (2 * k))}
    (m : Fin k) (hm : 1 ≤ m.val) (hmS : fundIdx m ∈ S) (B : Finset (Fin k))
    (hBS : ∀ r ∈ B, cycIdx r ∈ S)
    (h0 : (⟨0, by omega⟩ : Fin k) ∈ B ↔ (⟨k - 1, by omega⟩ : Fin k) ∉ B)
    (hstep : ∀ c : Fin k, 1 ≤ c.val → (c = m ↔ (c ∈ B ↔ ⟨c.val - 1, by omega⟩ ∉ B))) :
    ∃ T ∈ S.powerset, ∑ j ∈ T, rateHalfVec (ZMod 2) k j = Pi.single ⟨0, by omega⟩ 1 := by
  have hk0 : 0 < k := by omega
  refine ⟨({m} : Finset (Fin k)).image fundIdx ∪ B.image cycIdx, Finset.mem_powerset.mpr fun x hx ↦
    ?_, funext fun c ↦ ?_⟩
  · rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_image.mp h with ⟨i, hi, rfl⟩; exact Finset.mem_singleton.mp hi ▸ hmS
    · rcases Finset.mem_image.mp h with ⟨r, hr, rfl⟩; exact hBS r hr
  · rw [subset_sum_rateHalfVec_apply hk2]; by_cases hc0 : c.val = 0
    · rw [show c = ⟨0, hk0⟩ from Fin.ext hc0, cyclicPred_zero_eq hk0, Pi.single_eq_same,
        ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_singleton.mp h)
          (Fin.ne_of_val_ne (by dsimp; omega)), zero_add]
      by_cases h0B : (⟨0, hk0⟩ : Fin k) ∈ B <;> simp [h0B, h0.mp, mt h0.mpr]
    · rw [cyclicPred_of_pos c (by omega), Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      exact zmod2_three_ite_eq_zero (by rw [Finset.mem_singleton]; exact hstep c (by omega))

private lemma not_mem_span_e1_iff_avoidsE1 {k : ℕ} (hk2 : 2 ≤ k) (S : Finset (Fin (2 * k))) :
    Pi.single ⟨0, by omega⟩ (1 : ZMod 2) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
      AvoidsE1 k (by omega) S := by
  have hk0 : 0 < k := by omega
  have hk1 : k - 1 < k := by omega
  rw [mem_span_image_finset_zmod2_iff]
  refine ⟨fun hnot ↦ ⟨fun hf0 ↦ hnot ⟨{fundIdx ⟨0, hk0⟩},
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hf0), by simp⟩,
    fun m hm ⟨hmS, hB⟩ ↦ hnot (path_mem_powerset_sum_eq_e0 hk2 m hm hmS
      (Finset.univ.filter (·.val < m.val)) (fun _ hr ↦ hB _ (Finset.mem_filter.mp hr).2)
      (by have := m.is_lt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      fun c hc ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega),
    fun m hm ⟨hmS, hR⟩ ↦ hnot (path_mem_powerset_sum_eq_e0 hk2 m hm hmS
      (Finset.univ.filter (m.val ≤ ·.val)) (fun _ hr ↦ hR _ (Finset.mem_filter.mp hr).2)
      (by have := m.is_lt; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      fun c hc ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega)⟩,
    fun ⟨hf0, hnoB, hnoR⟩ ⟨T, hTS, hsum⟩ ↦ ?_⟩
  rw [Finset.mem_powerset] at hTS
  let A : Finset (Fin k) := Finset.univ.filter (fundIdx · ∈ T)
  let B : Finset (Fin k) := Finset.univ.filter (cycIdx · ∈ T)
  have hT_eq : T = A.image fundIdx ∪ B.image cycIdx := by
    ext j; rcases eq_fundIdx_or_eq_cycIdx j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [A, B, cycIdx_ne_fundIdx, fundIdx_ne_cycIdx]
  have hcoord (c : Fin k) : (if c ∈ A then (1 : ZMod 2) else 0) +
      ((if c ∈ B then 1 else 0) + (if cyclicPred c ∈ B then 1 else 0)) =
      (Pi.single ⟨0, hk0⟩ (1 : ZMod 2) : Fin k → ZMod 2) c := by
    rw [← hsum, hT_eq, subset_sum_rateHalfVec_apply hk2]
  have hmemA (m : Fin k) (hm1 : 1 ≤ m.val) (hxor : (if m ∈ B then (1 : ZMod 2) else 0) +
      (if cyclicPred m ∈ B then 1 else 0) = 1) : m ∈ A := by
    have hcm := hcoord m
    rw [hxor, Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))] at hcm
    by_contra h; simp [h] at hcm
  have h0A : (⟨0, hk0⟩ : Fin k) ∉ A := fun h0 ↦ hf0 (hTS (Finset.mem_filter.mp h0).2)
  have hc0 := hcoord ⟨0, hk0⟩
  simp only [h0A, ↓reduceIte, zero_add, cyclicPred_zero_eq hk0, Pi.single_eq_same] at hc0
  let M : Finset (Fin k) := Finset.univ.filter (· ∉ B)
  rcases ite_add_ite_eq_one_zmod2 hc0 with ⟨h0B, hlastB⟩ | ⟨h0B, hlastB⟩
  · have hM : M.Nonempty := ⟨⟨k - 1, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlastB⟩⟩
    let m := M.min' hM; have hmB : m ∉ B := (Finset.mem_filter.mp (Finset.min'_mem M hM)).2
    have hm1 : 1 ≤ m.val := by
      by_contra h0; exact hmB (by rw [show m = ⟨0, hk0⟩ from Fin.ext (by dsimp; omega)]; exact h0B)
    have hltB (r : Fin k) (hr : r.val < m.val) : r ∈ B := by
      by_contra hrB
      have := Fin.le_def.mp (Finset.min'_le M r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrB⟩))
      omega
    have hpmB : cyclicPred m ∈ B := by rw [cyclicPred_of_pos m hm1]; exact hltB _ (by dsimp; omega)
    exact hnoB m hm1 ⟨hTS (Finset.mem_filter.mp (hmemA m hm1 (by simp [hmB, hpmB]))).2,
      fun r hr ↦ hTS (Finset.mem_filter.mp (hltB r hr)).2⟩
  · have hM : M.Nonempty := ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0B⟩⟩
    let r₀ := M.max' hM; have hr₀B : r₀ ∉ B := (Finset.mem_filter.mp (Finset.max'_mem M hM)).2
    have hr₀_lt : r₀.val + 1 < k := by
      by_contra hge; have := r₀.is_lt
      exact hr₀B (by rw [show r₀ = ⟨k - 1, hk1⟩ from Fin.ext (by dsimp; omega)]; exact hlastB)
    let m : Fin k := ⟨r₀.val + 1, hr₀_lt⟩
    have hgeB (r : Fin k) (hr : m.val ≤ r.val) : r ∈ B := by
      by_contra hrB
      have := Fin.le_def.mp (Finset.le_max' M r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrB⟩))
      dsimp [m] at hr; omega
    have hpmB : cyclicPred m ∉ B := by
      rw [cyclicPred_of_pos m (by dsimp [m]; omega),
        show (⟨m.val - 1, by omega⟩ : Fin k) = r₀ from Fin.ext (by dsimp [m])]; exact hr₀B
    exact hnoR m (by dsimp [m]; omega)
      ⟨hTS (Finset.mem_filter.mp (hmemA m (by dsimp [m]; omega)
        (by simp [hgeB m le_rfl, hpmB]))).2, fun r hr ↦ hTS (Finset.mem_filter.mp (hgeB r hr)).2⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$ ($k \ge 2$), a subset $S \subseteq \mathrm{Fin}(2k)$ fails to
recover $E_1$ if and only if $E_1 \notin S$ and $S$ contains neither a blue path from $E_{1,2}$
nor a red path from $E_{k,1}$ to $\{E_2, \dots, E_k\}$. -/
theorem not_mem_span_e1_iff_avoid_monochromatic_paths {k : ℕ} (hk2 : 2 ≤ k)
    (S : Finset (Fin (2 * k))) :
    Pi.single ⟨0, by omega⟩ (1 : ZMod 2) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))) ↔
      fundIdx ⟨0, by omega⟩ ∉ S ∧
        (∀ m : Fin k, 1 ≤ m.val → ¬RecE1BluePath k S (cycIdx ⟨0, by omega⟩) (fundIdx m)) ∧
        (∀ m : Fin k, 1 ≤ m.val → ¬RecE1RedPath k S (cycIdx ⟨k - 1, by omega⟩) (fundIdx m)) := by
  rw [not_mem_span_e1_iff_avoidsE1 hk2]
  exact and_congr_right fun _ ↦ and_congr
    (forall_congr' fun m ↦ imp_congr_right fun hm ↦
      (not_congr (recE1BluePath_cycIdx_zero_fundIdx_iff (by omega) S hm)).symm)
    (forall_congr' fun m ↦ imp_congr_right fun hm ↦
      (not_congr (recE1RedPath_cycIdx_last_fundIdx_iff (by omega) S hm)).symm)

/-- Over $\mathbb{Z}/2\mathbb{Z}$ ($k \ge 2$), $\beta_F(\mathcal{G}_k, s)$ equals the number of
$s$-subsets of `recE1Vertices k` avoiding blue paths from $E_{1,2}$ and red paths from $E_{k,1}$
to $\{E_2, \dots, E_k\}$. -/
theorem betaFRateHalf_eq_card_recE1Vertices_avoid_paths {k s : ℕ} (hk2 : 2 ≤ k)
    [∀ S u v, Decidable (RecE1BluePath k S u v)] [∀ S u v, Decidable (RecE1RedPath k S u v)] :
    betaFRateHalf (ZMod 2) k s =
      (((recE1Vertices k).powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦
        (∀ m : Fin k, 1 ≤ m.val → ¬RecE1BluePath k S (cycIdx ⟨0, by omega⟩) (fundIdx m)) ∧
        (∀ m : Fin k, 1 ≤ m.val →
          ¬RecE1RedPath k S (cycIdx ⟨k - 1, by omega⟩) (fundIdx m)))).card := by
  classical
  have hk0 : 0 < k := by omega
  rw [betaFRateHalf_zmod2_eq_card_filter hk0]
  refine congr_arg Finset.card (Finset.ext fun S ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    not_mem_span_e1_iff_avoid_monochromatic_paths hk2, recE1Vertices_of_pos hk0,
    Finset.subset_erase]
  tauto

end RecE1Graph

section RedSuffixCounting

/-- The suffix pool $\{E_{m_0+1}, \dots, E_k\} \cup \{E_{m_0+1, m_0+2}, \dots, E_{k, 1}\}$ of
indices in $\mathrm{Fin}(2k)$ with coordinate index at least $m_0$. -/
def redSuffixPool (k m₀ : ℕ) : Finset (Fin (2 * k)) :=
  ((Finset.univ.filter fun i : Fin k ↦ m₀ ≤ i.val).image fundIdx) ∪
    ((Finset.univ.filter fun i : Fin k ↦ m₀ ≤ i.val).image cycIdx)
theorem redSuffixPool_def (k m₀ : ℕ) :
    redSuffixPool k m₀ = ((Finset.univ.filter fun i : Fin k ↦ m₀ ≤ i.val).image fundIdx) ∪
      ((Finset.univ.filter fun i : Fin k ↦ m₀ ≤ i.val).image cycIdx) := by rfl

theorem mem_redSuffixPool_iff {k m₀ : ℕ} {j : Fin (2 * k)} :
    j ∈ redSuffixPool k m₀ ↔ (∃ i : Fin k, m₀ ≤ i.val ∧ j = fundIdx i) ∨
      (∃ i : Fin k, m₀ ≤ i.val ∧ j = cycIdx i) := by
  rw [redSuffixPool_def, Finset.mem_union, Finset.mem_image, Finset.mem_image]; simp [eq_comm]
@[simp] theorem fundIdx_mem_redSuffixPool_iff {k m₀ : ℕ} {i : Fin k} :
    fundIdx i ∈ redSuffixPool k m₀ ↔ m₀ ≤ i.val := by
  simp [mem_redSuffixPool_iff, fundIdx_ne_cycIdx]
@[simp] theorem cycIdx_mem_redSuffixPool_iff {k m₀ : ℕ} {i : Fin k} :
    cycIdx i ∈ redSuffixPool k m₀ ↔ m₀ ≤ i.val := by
  simp [mem_redSuffixPool_iff, cycIdx_ne_fundIdx]

private def redSubPool (k m₀ d : ℕ) : Finset (Fin (2 * k)) :=
  ((Finset.univ.filter fun i : Fin k ↦ m₀ ≤ i.val ∧ i.val < m₀ + d).image fundIdx) ∪
    ((Finset.univ.filter fun i : Fin k ↦ m₀ ≤ i.val ∧ i.val < m₀ + d).image cycIdx)
private lemma fundIdx_mem_redSubPool {k m₀ d : ℕ} {i : Fin k} :
    fundIdx i ∈ redSubPool k m₀ d ↔ m₀ ≤ i.val ∧ i.val < m₀ + d := by
  simp only [redSubPool, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨by rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩) <;> [exact (fundIdx_injective h) ▸ ha;
    exact absurd h (cycIdx_ne_fundIdx a i)], fun h ↦ Or.inl ⟨i, h, rfl⟩⟩
private lemma cycIdx_mem_redSubPool {k m₀ d : ℕ} {i : Fin k} :
    cycIdx i ∈ redSubPool k m₀ d ↔ m₀ ≤ i.val ∧ i.val < m₀ + d := by
  simp only [redSubPool, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨by rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩) <;> [exact absurd h (fundIdx_ne_cycIdx a i);
    exact (cycIdx_injective h) ▸ ha], fun h ↦ Or.inr ⟨i, h, rfl⟩⟩

private lemma redSubPool_succ {k m₀ d : ℕ} (hd : m₀ + (d + 1) ≤ k) :
    redSubPool k m₀ (d + 1) = insert (cycIdx ⟨m₀ + d, by omega⟩)
      (insert (fundIdx ⟨m₀ + d, by omega⟩) (redSubPool k m₀ d)) := by
  ext x; rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp only [Finset.mem_insert, fundIdx_mem_redSubPool, cycIdx_mem_redSubPool]
  · refine ⟨fun h ↦ Or.inr (if hi : i.val = m₀ + d then Or.inl (congr_arg fundIdx (Fin.ext hi))
        else Or.inr ⟨h.1, by omega⟩), ?_⟩
    rintro (h | h | h); · exact absurd h (fundIdx_ne_cycIdx i _)
    · have := congr_arg Fin.val (fundIdx_injective h); dsimp at this; omega
    · exact ⟨h.1, by omega⟩
  · refine ⟨fun h ↦ if hi : i.val = m₀ + d then Or.inl (congr_arg cycIdx (Fin.ext hi))
        else Or.inr (Or.inr ⟨h.1, by omega⟩), ?_⟩
    rintro (h | h | h); · have := congr_arg Fin.val (cycIdx_injective h); dsimp at this; omega
    · exact absurd h (cycIdx_ne_fundIdx i _)
    · exact ⟨h.1, by omega⟩

private lemma card_redSubPool {k m₀ : ℕ} :
    ∀ {d : ℕ}, m₀ + d ≤ k → (redSubPool k m₀ d).card = 2 * d
  | 0, _ => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact absurd (fundIdx_mem_redSubPool.mp hx) (by omega)
      · exact absurd (cycIdx_mem_redSubPool.mp hx) (by omega))
  | d + 1, hd => by
      rw [redSubPool_succ hd, Finset.card_insert_of_notMem (by
          simp [cycIdx_ne_fundIdx, cycIdx_mem_redSubPool]),
        Finset.card_insert_of_notMem (by simp [fundIdx_mem_redSubPool]),
        card_redSubPool (by omega)]; omega

/-- For $m_0 \le k$, `redSuffixPool k m₀` has cardinality $2(k - m_0)$. -/
theorem card_redSuffixPool {k m₀ : ℕ} (hm₀ : m₀ ≤ k) :
    (redSuffixPool k m₀).card = 2 * (k - m₀) := by
  have hEq : redSuffixPool k m₀ = redSubPool k m₀ (k - m₀) := by
    ext x; rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [fundIdx_mem_redSuffixPool_iff, cycIdx_mem_redSuffixPool_iff,
        fundIdx_mem_redSubPool, cycIdx_mem_redSubPool] <;> (have := i.is_lt; omega)
  rw [hEq, card_redSubPool (by omega)]

private abbrev RedSubValid (k m₀ d : ℕ) (W : Finset (Fin (2 * k))) : Prop :=
  ∀ m : Fin k, m₀ ≤ m.val → m.val < m₀ + d →
    ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → t.val < m₀ + d → cycIdx t ∈ W)

private lemma card_redSubPool_valid {k m₀ : ℕ} :
    ∀ (d : ℕ), m₀ + d ≤ k → ∀ r : ℕ,
      (((redSubPool k m₀ d).powersetCard r).filter (RedSubValid k m₀ d)).card =
        (∑ j ∈ Finset.range (r + 1), chooseSub (2 * (m₀ + d)) (2 * j + 2 * m₀ + 1) (r - j)) +
          if r = d then 1 else 0
  | 0, _, 0 => by
      have hemp : redSubPool k m₀ 0 = ∅ := Finset.card_eq_zero.mp (card_redSubPool (by omega))
      rw [hemp, Finset.powersetCard_zero, Finset.filter_singleton,
        ite_eq_left_iff.mpr fun h ↦ absurd (fun m _ hm2 ↦ absurd hm2 (by omega)) h,
        Finset.card_singleton]; simp [chooseSub_of_lt]
  | 0, _, r + 1 => by
      have hemp : redSubPool k m₀ 0 = ∅ := Finset.card_eq_zero.mp (card_redSubPool (by omega))
      rw [hemp, Finset.powersetCard_eq_empty.mpr (by simp), ite_eq_right_iff.mpr (by omega),
        Finset.filter_empty, Finset.card_empty, add_zero, eq_comm]
      exact Finset.sum_eq_zero fun j _ ↦ chooseSub_of_lt (by omega)
  | d + 1, hd, r => by
      let n : Fin k := ⟨m₀ + d, by omega⟩
      have hpart := Finset.card_filter_add_card_filter_not
        (s := ((redSubPool k m₀ (d + 1)).powersetCard r).filter (RedSubValid k m₀ (d + 1)))
        (p := (cycIdx n ∈ ·))
      rw [Finset.filter_filter, Finset.filter_filter] at hpart
      have hnotMem : (((redSubPool k m₀ (d + 1)).powersetCard r).filter
          (fun W ↦ RedSubValid k m₀ (d + 1) W ∧ cycIdx n ∉ W)).card =
          chooseSub (2 * (m₀ + (d + 1))) (2 * 0 + 2 * m₀ + 1) (r - 0) := by
        have hEq : ((redSubPool k m₀ (d + 1)).powersetCard r).filter
            (fun W ↦ RedSubValid k m₀ (d + 1) W ∧ cycIdx n ∉ W) =
            ((redSubPool k m₀ (d + 1)).erase (cycIdx n)).powersetCard r := by
          ext W; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase]
          exact ⟨fun ⟨⟨hs, hc⟩, _, hn⟩ ↦ ⟨⟨hs, hn⟩, hc⟩, fun ⟨⟨hs, hn⟩, hc⟩ ↦
            ⟨⟨hs, hc⟩, fun m _ _ ⟨_, hall⟩ ↦
              hn (hall n (by dsimp [n]; omega) (by dsimp [n]; omega)), hn⟩⟩
        rw [hEq, Finset.card_powersetCard, Finset.card_erase_of_mem
          (cycIdx_mem_redSubPool.mpr ⟨by dsimp [n]; omega, by dsimp [n]; omega⟩),
          card_redSubPool hd, chooseSub_of_le (by omega)]
        exact congr_arg (Nat.choose · r) (by omega)
      rw [← hpart, hnotMem, add_comm]
      rcases r with _ | r'
      · have h0 : (((redSubPool k m₀ (d + 1)).powersetCard 0).filter
            (fun W ↦ RedSubValid k m₀ (d + 1) W ∧ cycIdx n ∈ W)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro W hW ⟨_, hcn⟩
          rw [Finset.powersetCard_zero, Finset.mem_singleton] at hW; simp [hW] at hcn
        rw [h0, add_zero]; simp
      · have hbij : (((redSubPool k m₀ (d + 1)).powersetCard (r' + 1)).filter
            (fun W ↦ RedSubValid k m₀ (d + 1) W ∧ cycIdx n ∈ W)).card =
            (((redSubPool k m₀ d).powersetCard r').filter (RedSubValid k m₀ d)).card := by
          refine Finset.card_bij' (fun W _ ↦ W.erase (cycIdx n)) (fun U _ ↦ insert (cycIdx n) U)
            (fun W hW ↦ ?_) (fun U hU ↦ ?_)
            (fun W hW ↦ Finset.insert_erase (Finset.mem_filter.mp hW).2.2) fun U hU ↦
              Finset.erase_insert fun hcn ↦ absurd ((Finset.mem_powersetCard.mp
                (Finset.mem_filter.mp hU).1).1 hcn) (by simp [cycIdx_mem_redSubPool, n])
          · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW ⊢
            have hfn : fundIdx n ∉ W := fun hfn ↦ hW.2.1 n (by dsimp [n]; omega)
              (by dsimp [n]; omega) ⟨hfn, fun t h1 _ ↦
                (show t = n from Fin.ext (by dsimp [n] at h1 ⊢; omega)) ▸ hW.2.2⟩
            refine ⟨⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hW.2.2, hW.1.2]; rfl⟩,
              fun m hm1 _ ⟨hfm, hall⟩ ↦ hW.2.1 m hm1 (by omega)
                ⟨Finset.mem_of_mem_erase hfm, fun t ht1 _ ↦ ?_⟩⟩
            · rcases Finset.mem_erase.mp hx with ⟨hxc, hxW⟩
              have hmem := hW.1.1 hxW; rw [redSubPool_succ hd] at hmem
              exact ((Finset.mem_insert.mp hmem).resolve_left hxc |>
                Finset.mem_insert.mp).resolve_left fun hEq ↦ hfn (hEq ▸ hxW)
            · by_cases htn : t = n
              · exact htn ▸ hW.2.2
              · exact Finset.mem_of_mem_erase
                  (hall t ht1 (by have := Fin.val_ne_of_ne htn; dsimp [n] at this; omega))
          · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
            have hcnU : cycIdx n ∉ U := fun h ↦
              absurd (cycIdx_mem_redSubPool.mp (hU.1.1 h)).2 (by dsimp [n]; omega)
            have hfnU : fundIdx n ∉ U := fun h ↦
              absurd (fundIdx_mem_redSubPool.mp (hU.1.1 h)).2 (by dsimp [n]; omega)
            have hsub : insert (cycIdx n) U ⊆ redSubPool k m₀ (d + 1) := by
              rw [redSubPool_succ hd]
              exact Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,
                hU.1.1.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))⟩
            refine ⟨⟨hsub, by rw [Finset.card_insert_of_notMem hcnU, hU.1.2]⟩,
              fun m hm1 _ ⟨hfm, hall⟩ ↦ ?_, Finset.mem_insert_self _ _⟩
            have hfmU : fundIdx m ∈ U :=
              (Finset.mem_insert.mp hfm).resolve_left (fundIdx_ne_cycIdx _ _)
            have hlt : m.val < m₀ + d := by
              by_contra hge
              exact hfnU (by rw [show n = m from Fin.ext (by dsimp [n]; omega)]; exact hfmU)
            exact hU.2 m hm1 hlt ⟨hfmU, fun t ht1 _ ↦ (Finset.mem_insert.mp
              (hall t ht1 (by omega))).resolve_left
              (cycIdx_injective.ne (Fin.ne_of_val_ne (by dsimp [n]; omega)))⟩
        rw [hbij, card_redSubPool_valid d (by omega) r']
        conv_rhs => rw [Finset.sum_range_succ']
        have hsum : ∑ j ∈ Finset.range (r' + 1),
            chooseSub (2 * (m₀ + (d + 1))) (2 * (j + 1) + 2 * m₀ + 1) (r' + 1 - (j + 1)) =
            ∑ j ∈ Finset.range (r' + 1),
              chooseSub (2 * (m₀ + d)) (2 * j + 2 * m₀ + 1) (r' - j) :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hle : 2 * j + 2 * m₀ + 1 ≤ 2 * (m₀ + d)
            · rw [chooseSub_of_le (by omega), chooseSub_of_le hle, Nat.succ_sub_succ_eq_sub,
                show 2 * (m₀ + (d + 1)) - (2 * (j + 1) + 2 * m₀ + 1) =
                  2 * (m₀ + d) - (2 * j + 2 * m₀ + 1) by omega]
            · rw [chooseSub_of_lt (by omega), chooseSub_of_lt (by omega)]
        rw [hsum, show (if r' + 1 = d + 1 then 1 else 0) = if r' = d then 1 else 0 by simp]; omega

/-- Number of $r$-subsets $W \subseteq \mathrm{redSuffixPool}(k, m_0)$ ($m_0 \le k$) that
avoid red suffix recovery of $\{E_{m_0+1}, \dots, E_k\}$. -/
theorem card_redSuffixPool_avoid_suffix {k m₀ : ℕ}
    (hm₀k : m₀ ≤ k) (r : ℕ) :
    (((redSuffixPool k m₀).powersetCard r).filter (fun W : Finset (Fin (2 * k)) ↦
      ∀ m : Fin k, m₀ ≤ m.val →
        ¬(fundIdx m ∈ W ∧ ∀ t : Fin k, m.val ≤ t.val → cycIdx t ∈ W))).card =
      (∑ j ∈ Finset.range (r + 1), chooseSub (2 * k) (2 * j + 2 * m₀ + 1) (r - j)) +
        if r = k - m₀ then 1 else 0 := by
  have hpool : redSuffixPool k m₀ = redSubPool k m₀ (k - m₀) := by
    ext x; rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp only [fundIdx_mem_redSuffixPool_iff, cycIdx_mem_redSuffixPool_iff,
        fundIdx_mem_redSubPool, cycIdx_mem_redSubPool] <;> (have := i.is_lt; omega)
  have hkEq : m₀ + (k - m₀) = k := by omega
  have hEq := card_redSubPool_valid (k := k) (m₀ := m₀) (k - m₀) (by omega) r
  have hrhs : (∑ j ∈ Finset.range (r + 1),
      chooseSub (2 * (m₀ + (k - m₀))) (2 * j + 2 * m₀ + 1) (r - j)) +
      (if r = k - m₀ then 1 else 0) =
      (∑ j ∈ Finset.range (r + 1), chooseSub (2 * k) (2 * j + 2 * m₀ + 1) (r - j)) +
      if r = k - m₀ then 1 else 0 := by rw [hkEq]
  refine (congr_arg Finset.card ?_).trans (hEq.trans hrhs)
  rw [hpool]; refine Finset.filter_congr fun W _ ↦ ?_; simp only [RedSubValid, hkEq]
  exact forall_congr' fun m ↦ imp_congr_right fun _ ↦
    ⟨fun h _ ⟨hfm, hall⟩ ↦ h ⟨hfm, fun t ht ↦ hall t ht t.is_lt⟩,
      fun h ⟨hfm, hall⟩ ↦ h m.is_lt ⟨hfm, fun t ht _ ↦ hall t ht⟩⟩

/-- Graph-theoretic form of `card_redSuffixPool_avoid_suffix`: counts $r$-subsets
$W \subseteq \mathrm{redSuffixPool}(k, m_0)$ ($1 \le m_0 \le k$) avoiding red paths in $G_k$ from
$E_{k,1}$ to $\{E_{m_0+1}, \dots, E_k\}$. -/
theorem card_redSuffixPool_avoid_redPath {k m₀ : ℕ} (hm₀1 : 1 ≤ m₀) (hm₀k : m₀ ≤ k) (r : ℕ)
    [∀ W u v, Decidable (RecE1RedPath k W u v)] :
    (((redSuffixPool k m₀).powersetCard r).filter (fun W : Finset (Fin (2 * k)) ↦
      ∀ m : Fin k, m₀ ≤ m.val →
        ¬RecE1RedPath k W (cycIdx ⟨k - 1, by omega⟩) (fundIdx m))).card =
      (∑ j ∈ Finset.range (r + 1), chooseSub (2 * k) (2 * j + 2 * m₀ + 1) (r - j)) +
        if r = k - m₀ then 1 else 0 := by
  rw [← card_redSuffixPool_avoid_suffix hm₀k r]
  exact congr_arg Finset.card (Finset.filter_congr fun W _ ↦ forall_congr' fun m ↦
    imp_congr_right fun _ ↦
      not_congr (recE1RedPath_cycIdx_last_fundIdx_iff (by omega) W (by omega)))

end RedSuffixCounting

section FundamentalRecoveryRecursion

private lemma betaFRateHalf_eq_card_computable {k s : ℕ} (hk2 : 2 ≤ k) :
    betaFRateHalf (ZMod 2) k s =
      ((Finset.univ.powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦
        (⟨0, by omega⟩ : Fin (2 * k)) ∉ S ∧
          (∀ m : Fin k, 1 ≤ m.val → ¬((⟨m.val, by omega⟩ : Fin (2 * k)) ∈ S ∧
            ∀ r : Fin k, r.val < m.val → (⟨r.val + k, by omega⟩ : Fin (2 * k)) ∈ S)) ∧
          (∀ m : Fin k, 1 ≤ m.val → ¬((⟨m.val, by omega⟩ : Fin (2 * k)) ∈ S ∧
            ∀ r : Fin k, m.val ≤ r.val → (⟨r.val + k, by omega⟩ : Fin (2 * k)) ∈ S)))).card := by
  classical
  rw [betaFRateHalf_zmod2_eq_card_filter (by omega)]
  refine congr_arg Finset.card (Finset.ext fun S ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    not_mem_span_e1_iff_avoidsE1 hk2, AvoidsE1, fundIdx_def, cycIdx_def]

private def expandCase2Emb {k : ℕ} (hk : 3 ≤ k) : Fin (2 * (k - 1)) ↪ Fin (2 * k) where
  toFun u := if u.val < k - 1 then ⟨u.val + 1, by omega⟩ else ⟨u.val + 2, by omega⟩
  inj' u v h := by
    have hv := congr_arg Fin.val h; dsimp only at hv
    split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega)

@[simp] private lemma expandCase2Emb_apply {k : ℕ} (hk : 3 ≤ k) (u : Fin (2 * (k - 1))) :
    expandCase2Emb hk u =
      if u.val < k - 1 then ⟨u.val + 1, by omega⟩ else ⟨u.val + 2, by omega⟩ := rfl

private lemma expandCase2Emb_fundIdx {k : ℕ} (hk : 3 ≤ k) (i : Fin (k - 1)) :
    expandCase2Emb hk (fundIdx i) = fundIdx ⟨i.val + 1, by omega⟩ := by
  ext; rw [expandCase2Emb_apply]; split_ifs with h
  · simp
  · simp [fundIdx_def] at h
private lemma expandCase2Emb_cycIdx {k : ℕ} (hk : 3 ≤ k) (i : Fin (k - 1)) :
    expandCase2Emb hk (cycIdx i) = cycIdx ⟨i.val + 1, by omega⟩ := by
  ext; rw [expandCase2Emb_apply]; split_ifs with h
  · simp [cycIdx_def] at h
  · simp; omega
private lemma expandCase2Emb_ne_zeros {k : ℕ} (hk : 3 ≤ k) (u : Fin (2 * (k - 1))) :
    expandCase2Emb hk u ≠ fundIdx ⟨0, by omega⟩ ∧ expandCase2Emb hk u ≠ cycIdx ⟨0, by omega⟩ := by
  refine ⟨Fin.ne_of_val_ne ?_, Fin.ne_of_val_ne ?_⟩ <;>
    (rw [expandCase2Emb_apply]; split_ifs <;> simp <;> omega)

private lemma avoidsE1_insert_map_expandCase2Emb_iff {k : ℕ} (hk : 3 ≤ k)
    (T : Finset (Fin (2 * (k - 1)))) :
    AvoidsE1 k (by omega) (insert (cycIdx ⟨0, by omega⟩) (T.map (expandCase2Emb hk))) ↔
      AvoidsE1 (k - 1) (by omega) T := by
  let S := insert (cycIdx ⟨0, by omega⟩) (T.map (expandCase2Emb hk))
  have hmf (m' : Fin (k - 1)) : fundIdx ⟨m'.val + 1, by omega⟩ ∈ S ↔ fundIdx m' ∈ T := by
    rw [Finset.mem_insert, or_iff_right (fundIdx_ne_cycIdx _ _), ← expandCase2Emb_fundIdx hk m',
      Finset.mem_map']
  have hmc (r' : Fin (k - 1)) : cycIdx ⟨r'.val + 1, by omega⟩ ∈ S ↔ cycIdx r' ∈ T := by
    rw [Finset.mem_insert, or_iff_right (cycIdx_injective.ne (Fin.ne_of_val_ne (by simp))),
      ← expandCase2Emb_cycIdx hk r', Finset.mem_map']
  have hf0_not : fundIdx ⟨0, by omega⟩ ∉ S := by
    rw [Finset.mem_insert, Finset.mem_map, not_or]
    exact ⟨fundIdx_ne_cycIdx _ _, fun ⟨u, _, hu⟩ ↦ (expandCase2Emb_ne_zeros hk u).1 hu⟩
  have hblue (m' : Fin (k - 1)) :
      (fundIdx ⟨m'.val + 1, by omega⟩ ∈ S ∧ ∀ r : Fin k, r.val < m'.val + 1 → cycIdx r ∈ S) ↔
        (fundIdx m' ∈ T ∧ ∀ r' : Fin (k - 1), r'.val < m'.val → cycIdx r' ∈ T) := by
    rw [hmf]; refine and_congr_right fun _ ↦ ⟨fun h r' hr' ↦
        (hmc r').mp (h ⟨r'.val + 1, by omega⟩ (by dsimp; omega)), fun h r hr ↦ ?_⟩
    by_cases hr0 : r.val = 0
    · exact (show r = ⟨0, by omega⟩ from Fin.ext hr0) ▸ Finset.mem_insert_self _ _
    · convert (hmc ⟨r.val - 1, by omega⟩).mpr (h _ (by dsimp at hr ⊢; omega)) using 2
      ext; dsimp; omega
  have hred (m' : Fin (k - 1)) :
      (fundIdx ⟨m'.val + 1, by omega⟩ ∈ S ∧ ∀ r : Fin k, m'.val + 1 ≤ r.val → cycIdx r ∈ S) ↔
        (fundIdx m' ∈ T ∧ ∀ r' : Fin (k - 1), m'.val ≤ r'.val → cycIdx r' ∈ T) := by
    rw [hmf]; refine and_congr_right fun _ ↦ ⟨fun h r' hr' ↦
        (hmc r').mp (h ⟨r'.val + 1, by omega⟩ (by dsimp; omega)), fun h r hr ↦ ?_⟩
    convert (hmc ⟨r.val - 1, by omega⟩).mpr (h _ (by dsimp at hr ⊢; omega)) using 2
    ext; dsimp; omega
  refine ⟨fun ⟨_, hB, hR⟩ ↦ ⟨fun hf0T ↦ hB ⟨1, by omega⟩ le_rfl ⟨(hmf ⟨0, by omega⟩).mpr hf0T,
      fun r hr ↦ (show r = ⟨0, by omega⟩ from Fin.ext (by dsimp at hr ⊢; omega)) ▸
        Finset.mem_insert_self _ _⟩,
      fun m' _ h ↦ hB ⟨m'.val + 1, by omega⟩ (by dsimp; omega) ((hblue m').mpr h),
      fun m' _ h ↦ hR ⟨m'.val + 1, by omega⟩ (by dsimp; omega) ((hred m').mpr h)⟩,
    fun ⟨hf0T, hBT, hRT⟩ ↦ ⟨hf0_not, fun m hm h ↦ ?_, fun m hm h ↦ ?_⟩⟩ <;>
    (by_cases hm1 : m.val = 1
     · rw [show m = ⟨1, by omega⟩ from Fin.ext hm1] at h; exact hf0T ((hmf ⟨0, by omega⟩).mp h.1)
     · rw [show m = ⟨(⟨m.val - 1, by omega⟩ : Fin (k - 1)).val + 1, by omega⟩ from
         Fin.ext (by dsimp; omega)] at h
       first | exact hBT _ (by dsimp; omega) ((hblue _).mp h)
             | exact hRT _ (by dsimp; omega) ((hred _).mp h))

private lemma card_avoid_e1_cycIdx_zero_mem {k s : ℕ} (hk : 3 ≤ k) (hs : 1 ≤ s) :
    (((Finset.univ.powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦
      AvoidsE1 k (by omega) S ∧ cycIdx ⟨0, by omega⟩ ∈ S))).card =
      betaFRateHalf (ZMod 2) (k - 1) (s - 1) := by
  classical
  have hk0 : 0 < k := by omega
  have hc0 (X : Finset (Fin (2 * (k - 1)))) : cycIdx ⟨0, hk0⟩ ∉ X.map (expandCase2Emb hk) := by
    rw [Finset.mem_map]; rintro ⟨u, _, hu⟩; exact (expandCase2Emb_ne_zeros hk u).2 hu
  rw [betaFRateHalf_zmod2_eq_card_filter (by omega : 0 < k - 1)]; symm
  refine Finset.card_bij (fun T _ ↦ insert (cycIdx ⟨0, hk0⟩) (T.map (expandCase2Emb hk)))
    (fun T hT ↦ ?_) (fun T₁ _ T₂ _ hEq ↦ ?_) fun S hS ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      not_mem_span_e1_iff_avoidsE1 (by omega : 2 ≤ k - 1)] at hT ⊢
    exact ⟨by rw [Finset.card_insert_of_notMem (hc0 T), Finset.card_map, hT.1]; omega,
      (avoidsE1_insert_map_expandCase2Emb_iff hk T).mpr hT.2, Finset.mem_insert_self _ _⟩
  · have h := congr_arg (·.erase (cycIdx ⟨0, hk0⟩)) hEq
    rw [Finset.erase_insert (hc0 T₁), Finset.erase_insert (hc0 T₂)] at h
    exact Finset.map_injective (expandCase2Emb hk) h
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    let T := Finset.univ.filter fun u ↦ expandCase2Emb hk u ∈ S
    have hmap : T.map (expandCase2Emb hk) = S.erase (cycIdx ⟨0, hk0⟩) := by
      ext x; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      refine ⟨by rintro ⟨u, huS, rfl⟩; exact ⟨(expandCase2Emb_ne_zeros hk u).2, huS⟩,
        fun ⟨hne, hxS⟩ ↦ ?_⟩
      have hx0 : x.val ≠ 0 := fun h ↦ hS.2.1.1 (by
        rw [show x = fundIdx ⟨0, hk0⟩ from Fin.ext (by simp [h])] at hxS; exact hxS)
      have hxk : x.val ≠ k := fun h ↦ hne (Fin.ext (by simp [h]))
      have hpre : ∃ u : Fin (2 * (k - 1)), expandCase2Emb hk u = x := by
        by_cases hlt : x.val < k
        · exact ⟨⟨x.val - 1, by omega⟩, Fin.ext (by
            rw [expandCase2Emb_apply]; split_ifs <;> dsimp at * <;> omega)⟩
        · exact ⟨⟨x.val - 2, by omega⟩, Fin.ext (by
            rw [expandCase2Emb_apply]; split_ifs <;> dsimp at * <;> omega)⟩
      rcases hpre with ⟨u, rfl⟩; exact ⟨u, hxS, rfl⟩
    have hS_eq : insert (cycIdx ⟨0, hk0⟩) (T.map (expandCase2Emb hk)) = S := by
      rw [hmap, Finset.insert_erase hS.2.2]
    refine ⟨T, ?_, hS_eq⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      not_mem_span_e1_iff_avoidsE1 (by omega : 2 ≤ k - 1)]
    exact ⟨by rw [← Finset.card_map (expandCase2Emb hk), hmap,
        Finset.card_erase_of_mem hS.2.2, hS.1],
      (avoidsE1_insert_map_expandCase2Emb_iff hk T).mp (hS_eq.symm ▸ hS.2.1)⟩

private lemma card_avoid_e1_cycIdx_zero_notMem {k s : ℕ} (hk : 3 ≤ k) :
    (((Finset.univ.powersetCard s).filter (fun S : Finset (Fin (2 * k)) ↦
      AvoidsE1 k (by omega) S ∧ cycIdx ⟨0, by omega⟩ ∉ S))).card =
      (∑ j ∈ Finset.range (s + 1), chooseSub (2 * k) (2 * j + 3) (s - j)) +
        if s = k - 1 then 1 else 0 := by
  have hk0 : 0 < k := by omega
  have hEq := card_redSuffixPool_avoid_suffix (k := k) (m₀ := 1) (by omega) s
  simp only [show ∀ j, 2 * j + 2 * 1 + 1 = 2 * j + 3 by intro j; omega] at hEq
  rw [← hEq]; refine congr_arg Finset.card (Finset.ext fun S ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  have hsub : S ⊆ redSuffixPool k 1 ↔ fundIdx ⟨0, hk0⟩ ∉ S ∧ cycIdx ⟨0, hk0⟩ ∉ S := by
    refine ⟨fun h ↦ ⟨fun hf ↦ by have := fundIdx_mem_redSuffixPool_iff.mp (h hf); simp at this,
        fun hc ↦ by have := cycIdx_mem_redSuffixPool_iff.mp (h hc); simp at this⟩,
      fun ⟨hf0, hc0⟩ x hx ↦ ?_⟩
    rcases eq_fundIdx_or_eq_cycIdx x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [fundIdx_mem_redSuffixPool_iff]; by_contra hlt
      exact hf0 (by rw [show i = ⟨0, hk0⟩ from Fin.ext (by dsimp; omega)] at hx; exact hx)
    · rw [cycIdx_mem_redSuffixPool_iff]; by_contra hlt
      exact hc0 (by rw [show i = ⟨0, hk0⟩ from Fin.ext (by dsimp; omega)] at hx; exact hx)
  refine ⟨fun ⟨hScard, ⟨hf0, _, hnoR⟩, hc0⟩ ↦ ⟨⟨hsub.mpr ⟨hf0, hc0⟩, hScard⟩, hnoR⟩,
    fun ⟨⟨hSsub, hScard⟩, hnoR⟩ ↦ ?_⟩
  rcases hsub.mp hSsub with ⟨hf0, hc0⟩
  exact ⟨hScard, ⟨hf0, fun m hm ⟨_, hall⟩ ↦ hc0 (hall ⟨0, hk0⟩ hm), hnoR⟩, hc0⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_F(\mathcal{G}_1, s) = 0$ for all $s \ge 1$. -/
theorem betaFRateHalf_one {s : ℕ} (hs : 1 ≤ s) : betaFRateHalf (ZMod 2) 1 s = 0 := by
  classical
  rw [betaFRateHalf_zmod2_eq_card_filter Nat.zero_lt_one, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro S hS hnot; rw [Finset.mem_powersetCard] at hS
  obtain ⟨j, hjS⟩ := Finset.card_pos.mp (by omega : 0 < S.card); refine hnot ?_
  have hjv : rateHalfVec (ZMod 2) 1 j = Pi.single ⟨0, Nat.zero_lt_one⟩ 1 := by
    rcases eq_fundIdx_or_eq_cycIdx j with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [rateHalfVec_fundIdx, Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]
    · rw [rateHalfVec_cycIdx_of_lt_two (by omega), Subsingleton.elim i ⟨0, Nat.zero_lt_one⟩]
  rw [← hjv]; exact Submodule.subset_span ⟨j, hjS, rfl⟩

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_F(\mathcal{G}_k, 1) = 2k - 1$ for all $k > 1$. -/
theorem betaFRateHalf_s_one {k : ℕ} (hk : 1 < k) : betaFRateHalf (ZMod 2) k 1 = 2 * k - 1 := by
  classical
  rw [betaFRateHalf_eq_card_recE1Vertices_avoid_paths (by omega), Finset.filter_eq_self.mpr ?_,
    Finset.card_powersetCard, card_recE1Vertices (by omega), Nat.choose_one_right]
  intro S hS; rw [Finset.mem_powersetCard] at hS; rcases Finset.card_eq_one.mp hS.2 with ⟨x, rfl⟩
  refine ⟨fun m _ hbp ↦ ?_, fun m _ hrp ↦ ?_⟩
  · rcases (recE1BluePath_def k {x} _ _).mp hbp with ⟨h1, h2, _⟩
    exact cycIdx_ne_fundIdx _ _
      ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
  · rcases (recE1RedPath_def k {x} _ _).mp hrp with ⟨h1, h2, _⟩
    exact cycIdx_ne_fundIdx _ _
      ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_F(\mathcal{G}_2, 2) = 1$. -/
theorem betaFRateHalf_two_two : betaFRateHalf (ZMod 2) 2 2 = 1 := by
  rw [betaFRateHalf_eq_card_computable (by omega)]; decide

/-- Over $\mathbb{Z}/2\mathbb{Z}$, $\beta_F(\mathcal{G}_2, 3) = 0$. -/
theorem betaFRateHalf_two_three : betaFRateHalf (ZMod 2) 2 3 = 0 := by
  rw [betaFRateHalf_eq_card_computable (by omega)]; decide

private lemma betaFRateHalf_two_of_ge_four {s : ℕ} (hs : 4 ≤ s) :
    betaFRateHalf (ZMod 2) 2 s = 0 := by
  classical
  rw [betaFRateHalf_eq_card_recE1Vertices_avoid_paths (by omega), Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]; intro S hS _; rw [Finset.mem_powersetCard] at hS
  have hle := Finset.card_le_card hS.1; rw [card_recE1Vertices (by omega), hS.2] at hle; omega

/-- Master first-order recursion for $\beta_F(\mathcal{G}_k, s)$ over $\mathbb{Z}/2\mathbb{Z}$
for all $k \ge 3$ and $s \ge 1$. -/
theorem betaFRateHalf_rec {k s : ℕ} (hk : 3 ≤ k) (hs : 1 ≤ s) :
    betaFRateHalf (ZMod 2) k s = betaFRateHalf (ZMod 2) (k - 1) (s - 1) +
      (∑ j ∈ Finset.range (s + 1), chooseSub (2 * k) (2 * j + 3) (s - j)) +
      if s = k - 1 then 1 else 0 := by
  classical
  have hk0 : 0 < k := by omega
  rw [betaFRateHalf_zmod2_eq_card_filter hk0, show ((Finset.univ.powersetCard s).filter
      (fun S : Finset (Fin (2 * k)) ↦ Pi.single ⟨0, hk0⟩ (1 : ZMod 2) ∉
        Submodule.span (ZMod 2) (rateHalfVec (ZMod 2) k '' (S : Set (Fin (2 * k)))))).card =
      ((Finset.univ.powersetCard s).filter (AvoidsE1 k hk0)).card from
    congr_arg Finset.card (Finset.filter_congr fun S _ ↦
      not_mem_span_e1_iff_avoidsE1 (by omega) S)]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.powersetCard s).filter (AvoidsE1 k hk0)) (p := (cycIdx ⟨0, hk0⟩ ∈ ·))
  rw [Finset.filter_filter, Finset.filter_filter] at hpart
  rw [← hpart, card_avoid_e1_cycIdx_zero_mem hk hs, card_avoid_e1_cycIdx_zero_notMem hk, add_assoc]

/-- Recursion branch for $k \ge 3$ and $s = k - 1$ over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem betaFRateHalf_rec_eq_sub_one {k s : ℕ} (hk : 3 ≤ k) (hs : s = k - 1) :
    betaFRateHalf (ZMod 2) k s = betaFRateHalf (ZMod 2) (k - 1) (s - 1) +
      (∑ j ∈ Finset.range (s + 1), chooseSub (2 * k) (2 * j + 3) (s - j)) + 1 := by
  rw [betaFRateHalf_rec hk (by omega)]; simp [hs]

/-- Recursion branch for $k \ge 3$, $2 \le s$, and $s \ne k - 1$ over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem betaFRateHalf_rec_ne_sub_one {k s : ℕ} (hk : 3 ≤ k) (hs2 : 2 ≤ s) (hne : s ≠ k - 1) :
    betaFRateHalf (ZMod 2) k s = betaFRateHalf (ZMod 2) (k - 1) (s - 1) +
      ∑ j ∈ Finset.range (s + 1), chooseSub (2 * k) (2 * j + 3) (s - j) := by
  rw [betaFRateHalf_rec hk (by omega)]; simp [hne]

/-- Vanishing branch for $k \ge 3$ and $s \ge 2k - 2$ over $\mathbb{Z}/2\mathbb{Z}$. -/
theorem betaFRateHalf_of_ge {k s : ℕ} (hk : 3 ≤ k) (hs : 2 * k - 2 ≤ s) :
    betaFRateHalf (ZMod 2) k s = 0 := betaFRateHalf_eq_zero_of_ge (ZMod 2) hk hs

/-- Complete piecewise recursive characterization of $\beta_F(\mathcal{G}_k, s)$ over
$\mathbb{Z}/2\mathbb{Z}$ for all $k \ge 1$ and $s \ge 1$. -/
theorem betaFRateHalf_eq {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    betaFRateHalf (ZMod 2) k s =
      if k = 1 then 0
      else if s = 1 then 2 * k - 1
      else if k = 2 ∧ s = 2 then 1
      else if k = 2 ∧ s = 3 then 0
      else if 3 ≤ k ∧ s = k - 1 then
        betaFRateHalf (ZMod 2) (k - 1) (s - 1) +
          (∑ j ∈ Finset.range (s + 1), chooseSub (2 * k) (2 * j + 3) (s - j)) + 1
      else if 3 ≤ k ∧ 2 ≤ s ∧ s ≤ 2 * k - 3 then
        betaFRateHalf (ZMod 2) (k - 1) (s - 1) +
          ∑ j ∈ Finset.range (s + 1), chooseSub (2 * k) (2 * j + 3) (s - j)
      else 0 := by
  split_ifs with h1 h2 h3 h4 h5 h6
  · subst h1; exact betaFRateHalf_one hs
  · subst h2; exact betaFRateHalf_s_one (by omega)
  · rcases h3 with ⟨rfl, rfl⟩; exact betaFRateHalf_two_two
  · rcases h4 with ⟨rfl, rfl⟩; exact betaFRateHalf_two_three
  · exact betaFRateHalf_rec_eq_sub_one h5.1 h5.2
  · exact betaFRateHalf_rec_ne_sub_one h6.1 h6.2.1 fun hEq ↦ h5 ⟨h6.1, hEq⟩
  · by_cases hk2 : k = 2
    · subst hk2; exact betaFRateHalf_two_of_ge_four (by omega)
    · exact betaFRateHalf_of_ge (by omega) (by omega)

end FundamentalRecoveryRecursion

end Papers.arxiv_2411_08924

end
