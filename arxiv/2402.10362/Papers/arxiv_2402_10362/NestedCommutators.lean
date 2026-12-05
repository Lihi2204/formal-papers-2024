module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.EnergyLeakage

/-!
# Combinatorial Structure and Leakage Bounds for Nested Commutators

This module formalizes Supplemental Material Section IV (Table II, "Terms of nested commutators")
and the single- and multi-commutator leakage bounds of Supplemental Material Section III
(Eqs. (19)–(22)):

1. Every order-`n` nested commutator `[H_{m_n}, \dots, [H_{m_1}, H_m]\dots]` (`n ≥ 1`) decomposes
   as a sum of at most `L (kd)^n n!` supported operators, each with support size at most `(n+1)k`
   and operator norm at most `J^{n+1}` (Table II).
2. Consequently, its full spectral norm satisfies
   `\|[H_{m_n}, \dots, [H_{m_1}, H_m]\dots]\| \le L (kd)^n n! J^{n+1}`.
3. Applying Arad–Kuwahara–Landau Theorem 2.1 term by term yields the single nested-commutator
   leakage bound (Eqs. (19)–(20)):
   `\|\Pi_{>\Lambda'} [H_{m_n}, \dots, [H_{m_1}, H_m]\dots] \Pi_{\le \Lambda}\|`
   `\le \ell_n e^{-\lambda(\Lambda' - \Lambda)}`
   (for all `n ≥ 1`, and also for `n = 0` whenever `\Lambda \le \Lambda'`).
4. For any finite product of nested commutators of orders `n_1, \dots, n_j` (`n_r \ge 1`), the
   multiplicative leakage bound (Eq. (22)) holds:
   `\|\Pi_{>\Lambda'} C_1 \cdots C_j \Pi_{\le \Lambda}\|`
   `\le (\prod_r \ell_{n_r}) e^{-\lambda(\Lambda' - \Lambda)}`.

## Main results

- `exists_supportedOp_decomp_nestedCommFin`: Table II decomposition of order-`n` nested commutators.
- `norm_nestedCommFin_le`: operator norm bound `L (kd)^n n! J^{n+1}` for `n ≥ 1`.
- `leakage_groupOp_le`: order-`0` leakage bound for a single Hamiltonian group `H_m`.
- `leakage_nestedCommFin_le`: Eq. (19) single nested-commutator leakage bound.
- `leakage_prod_nestedCommFin_le`: Eq. (22) multiplicative leakage bound for commutator products.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An operator on `E` together with a finite site support `supp ⊆ V` such that every local term
of `H` with support disjoint from `supp` commutes with `op`. -/
@[ext]
structure SupportedOp (H : LocalHamiltonian E V) where
  /-- The underlying bounded operator on `E`. -/
  op : E →L[ℂ] E
  /-- The finite subset of sites supporting `op`. -/
  supp : Finset V
  /-- Commutativity with all local terms of `H` supported outside `supp`. -/
  comm_outside : ∀ p : TermIdx H, Disjoint (H.term p.1 p.2).supp supp →
    Commute (H.term p.1 p.2).op op

namespace SupportedOp

/-- Product of two supported operators is supported on the union of their supports. -/
def mul {H : LocalHamiltonian E V} (a b : SupportedOp H) : SupportedOp H where
  op := a.op * b.op
  supp := a.supp ∪ b.supp
  comm_outside p hp := by
    rw [Finset.disjoint_union_right] at hp
    exact (a.comm_outside p hp.1).mul_right (b.comm_outside p hp.2)

/-- Support size bound for the product of two supported operators. -/
theorem card_supp_mul_le {H : LocalHamiltonian E V} (a b : SupportedOp H) :
    (a.mul b).supp.card ≤ a.supp.card + b.supp.card :=
  Finset.card_union_le a.supp b.supp

/-- Norm bound for the product of two supported operators. -/
theorem norm_mul_le {H : LocalHamiltonian E V} (a b : SupportedOp H) :
    ‖(a.mul b).op‖ ≤ ‖a.op‖ * ‖b.op‖ :=
  _root_.norm_mul_le a.op b.op

end SupportedOp

/-- Counting local terms in a single group `H_m` whose support intersects `S`: at most `|S| * d`. -/
theorem card_group_not_disjoint_le (H : LocalHamiltonian E V) (m : Fin H.M) (S : Finset V) :
    (Finset.univ.filter fun α : Fin (H.numTerms m) ↦
      ¬ Disjoint (H.term m α).supp S).card ≤ S.card * H.d := by
  classical
  have hsub : (Finset.univ.filter fun α : Fin (H.numTerms m) ↦ ¬ Disjoint (H.term m α).supp S) ⊆
      S.biUnion fun v ↦ Finset.univ.filter fun α : Fin (H.numTerms m) ↦
        v ∈ (H.term m α).supp := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_disjoint_iff] at hα
    obtain ⟨v, hv1, hv2⟩ := hα
    exact Finset.mem_biUnion.mpr ⟨v, hv2, Finset.mem_filter.mpr ⟨Finset.mem_univ α, hv1⟩⟩
  calc (Finset.univ.filter fun α : Fin (H.numTerms m) ↦ ¬ Disjoint (H.term m α).supp S).card
      ≤ (S.biUnion fun v ↦ Finset.univ.filter fun α : Fin (H.numTerms m) ↦
          v ∈ (H.term m α).supp).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ S, (Finset.univ.filter fun α : Fin (H.numTerms m) ↦
          v ∈ (H.term m α).supp).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, H.d := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hle_sum :
            (Finset.univ.filter fun α : Fin (H.numTerms m) ↦ v ∈ (H.term m α).supp).card ≤
            ∑ m' : Fin H.M, (Finset.univ.filter fun α : Fin (H.numTerms m') ↦
              v ∈ (H.term m' α).supp).card :=
          Finset.single_le_sum (f := fun m' : Fin H.M ↦
            (Finset.univ.filter fun α : Fin (H.numTerms m') ↦ v ∈ (H.term m' α).supp).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
        exact hle_sum.trans (H.degree_le v)
    _ = S.card * H.d := by simp

/-- One step of commuting a Hamiltonian group `H_{m'}` with a single `SupportedOp`:
produces a list of at most `|t.supp| * d` supported operators, each with support size
`≤ |t.supp| + k` and norm `≤ J * ‖t.op‖`, summing to `[H_{m'}, t.op]`. -/
theorem exists_supportedOp_decomp_comm_group (H : LocalHamiltonian E V) (m' : Fin H.M)
    (t : SupportedOp H) :
    ∃ ts : List (SupportedOp H),
      (ts.map (·.op)).sum = opComm (H.groupOp m') t.op ∧
      ts.length ≤ t.supp.card * H.d ∧
      (∀ u ∈ ts, u.supp.card ≤ t.supp.card + H.k) ∧
      (∀ u ∈ ts, ‖u.op‖ ≤ H.J * ‖t.op‖) := by
  classical
  choose shift hshift using H.shifted_norm_le
  let sh : Fin (H.numTerms m') → E →L[ℂ] E :=
    fun α ↦ (H.term m' α).op + (shift m' α : ℂ) • 1
  let active : Finset (Fin (H.numTerms m')) :=
    Finset.univ.filter fun α ↦ ¬ Disjoint (H.term m' α).supp t.supp
  let mkTerm : Fin (H.numTerms m') → SupportedOp H := fun α ↦
    { op := opComm (sh α) t.op
      supp := t.supp ∪ (H.term m' α).supp
      comm_outside := fun p hp ↦ by
        rw [Finset.disjoint_union_right] at hp
        have hp_t : Commute (H.term p.1 p.2).op t.op := t.comm_outside p hp.1
        have hp_m : Commute (H.term p.1 p.2).op (H.term m' α).op :=
          H.disjoint_commute p.1 p.2 m' α hp.2
        have hp_sh : Commute (H.term p.1 p.2).op (sh α) :=
          hp_m.add_right ((Commute.one_right _).smul_right _)
        exact commute_opComm hp_sh hp_t }
  refine ⟨active.toList.map mkTerm, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, Function.comp_def]
    have hlist : (active.toList.map fun α ↦ (mkTerm α).op).sum =
        ∑ α ∈ active, opComm (sh α) t.op := by
      simp [mkTerm]
    rw [hlist, H.groupOp_eq, opComm_sum_left]
    have hcongr : ∑ α : Fin (H.numTerms m'), opComm (H.term m' α).op t.op =
        ∑ α : Fin (H.numTerms m'), opComm (sh α) t.op :=
      Finset.sum_congr rfl fun α _ ↦ (opComm_add_smul_one_left _ _ _).symm
    rw [hcongr]
    refine Finset.sum_subset (Finset.subset_univ active) fun α _ hα ↦ ?_
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hα
    have hcomm : Commute (H.term m' α).op t.op := t.comm_outside ⟨m', α⟩ hα
    rw [opComm_add_smul_one_left, opComm_eq_zero_of_commute hcomm]
  · rw [List.length_map, Finset.length_toList]
    exact card_group_not_disjoint_le H m' t.supp
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨α, _, rfl⟩ := hu
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (H.supp_card_le m' α) _)
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨α, _, rfl⟩ := hu
    calc ‖opComm (sh α) t.op‖
        ≤ 2 * ‖sh α‖ * ‖t.op‖ := norm_opComm_le _ _
      _ ≤ 2 * (H.J / 2) * ‖t.op‖ := by gcongr; exact hshift m' α
      _ = H.J * ‖t.op‖ := by ring

/-- Shifted decomposition of a single Hamiltonian group `H_m` (order `0` row of Table II):
`H_m` equals a sum of at most `L` supported operators (each of support size `≤ k` and norm
`≤ J / 2 ≤ J`) plus a scalar multiple of the identity. -/
theorem exists_supportedOp_decomp_groupOp (H : LocalHamiltonian E V) (m : Fin H.M) :
    ∃ (ts : List (SupportedOp H)) (c : ℝ),
      (ts.map (·.op)).sum + (c : ℂ) • (1 : E →L[ℂ] E) = H.groupOp m ∧
      ts.length ≤ H.L ∧
      (∀ u ∈ ts, u.supp.card ≤ H.k) ∧
      (∀ u ∈ ts, ‖u.op‖ ≤ H.J) := by
  classical
  choose shift hshift using H.shifted_norm_le
  let mkTerm : Fin (H.numTerms m) → SupportedOp H := fun α ↦
    { op := (H.term m α).op + (shift m α : ℂ) • 1
      supp := (H.term m α).supp
      comm_outside := fun p hp ↦
        (H.disjoint_commute p.1 p.2 m α hp).add_right ((Commute.one_right _).smul_right _) }
  refine ⟨(Finset.univ : Finset (Fin (H.numTerms m))).toList.map mkTerm,
    -(∑ α : Fin (H.numTerms m), shift m α), ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, Function.comp_def]
    have hlist :
        ((Finset.univ : Finset (Fin (H.numTerms m))).toList.map fun α ↦ (mkTerm α).op).sum =
        ∑ α : Fin (H.numTerms m), ((H.term m α).op + (shift m α : ℂ) • 1) := by
      simp [mkTerm]
    rw [hlist, Finset.sum_add_distrib, ← Finset.sum_smul, H.groupOp_eq]
    simp only [Complex.ofReal_neg, Complex.ofReal_sum, neg_smul, add_assoc, add_neg_cancel,
      add_zero]
  · rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
    exact H.numTerms_le m
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨α, _, rfl⟩ := hu
    exact H.supp_card_le m α
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨α, _, rfl⟩ := hu
    have h1 : ‖(mkTerm α).op‖ ≤ H.J / 2 := hshift m α
    linarith [H.J_pos]

/-- Helper for flattening a list of operator decompositions. -/
private theorem sum_map_flatMap {α B : Type*} [AddCommMonoid B] (l : List α) (g : α → List B) :
    (l.flatMap g).sum = (l.map fun a ↦ (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper for bounding the length of `List.flatMap`. -/
private theorem length_flatMap_le {α β : Type*} (l : List α) (g : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ B) :
    (l.flatMap g).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    omega

/-- Supplemental Material Section IV (Table II):
every order-`n` nested commutator `[H_{m_n}, \dots, [H_{m_1}, H_m]\dots]` (`n ≥ 1`) decomposes
as a sum of at most `L (kd)^n n!` supported operators, each with support size at most `(n + 1) k`
and spectral norm at most `J^{n + 1}`. -/
theorem exists_supportedOp_decomp_nestedCommFin (H : LocalHamiltonian E V) :
    ∀ {n : ℕ} (_hn : 1 ≤ n) (seq : Fin n → Fin H.M) (m : Fin H.M),
      ∃ ts : List (SupportedOp H),
        (ts.map (·.op)).sum = nestedCommFin H.groupOp seq m ∧
        ts.length ≤ H.L * (H.k * H.d) ^ n * n.factorial ∧
        (∀ u ∈ ts, u.supp.card ≤ (n + 1) * H.k) ∧
        (∀ u ∈ ts, ‖u.op‖ ≤ H.J ^ (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro hn
    omega
  | succ n ih =>
    intro _ seq m
    cases n with
    | zero =>
      obtain ⟨ts₀, c₀, hsum₀, hlen₀, hsupp₀, hnorm₀⟩ := exists_supportedOp_decomp_groupOp H m
      choose step hstep_sum hstep_len hstep_supp hstep_norm using
        fun t : SupportedOp H ↦ exists_supportedOp_decomp_comm_group H (seq 0) t
      refine ⟨ts₀.flatMap step, ?_, ?_, ?_, ?_⟩
      · rw [List.map_flatMap, sum_map_flatMap]
        have hmap : ts₀.map (fun t ↦ ((step t).map (·.op)).sum) =
            ts₀.map (fun t ↦ opComm (H.groupOp (seq 0)) t.op) :=
          List.map_congr_left fun t _ ↦ hstep_sum t
        rw [hmap]
        have hcomm_list : ∀ l : List (E →L[ℂ] E),
            (l.map (opComm (H.groupOp (seq 0)))).sum = opComm (H.groupOp (seq 0)) l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ihxs => simp [opComm_add_right, ihxs]
        have hcomp : (fun t : SupportedOp H ↦ opComm (H.groupOp (seq 0)) t.op) =
            opComm (H.groupOp (seq 0)) ∘ (·.op) := rfl
        rw [hcomp, ← List.map_map, hcomm_list]
        rw [nestedCommFin_succ, nestedCommFin_zero, ← hsum₀, opComm_add_smul_one_right]
      · have hlen := length_flatMap_le ts₀ step (H.k * H.d) fun t ht ↦
          (hstep_len t).trans (Nat.mul_le_mul_right H.d (hsupp₀ t ht))
        calc (ts₀.flatMap step).length
            ≤ ts₀.length * (H.k * H.d) := hlen
          _ ≤ H.L * (H.k * H.d) := Nat.mul_le_mul_right _ hlen₀
          _ = H.L * (H.k * H.d) ^ 1 * Nat.factorial 1 := by simp
      · intro u hu
        rw [List.mem_flatMap] at hu
        obtain ⟨t, ht, hut⟩ := hu
        calc u.supp.card ≤ t.supp.card + H.k := hstep_supp t u hut
          _ ≤ H.k + H.k := Nat.add_le_add_right (hsupp₀ t ht) H.k
          _ = (1 + 1) * H.k := by ring
      · intro u hu
        rw [List.mem_flatMap] at hu
        obtain ⟨t, ht, hut⟩ := hu
        calc ‖u.op‖ ≤ H.J * ‖t.op‖ := hstep_norm t u hut
          _ ≤ H.J * H.J := mul_le_mul_of_nonneg_left (hnorm₀ t ht) H.J_pos.le
          _ = H.J ^ (1 + 1) := by ring
    | succ n =>
      obtain ⟨ts, hsum, hlen, hsupp, hnorm⟩ :=
        ih (Nat.succ_pos n) (fun i ↦ seq i.succ) m
      choose step hstep_sum hstep_len hstep_supp hstep_norm using
        fun t : SupportedOp H ↦ exists_supportedOp_decomp_comm_group H (seq 0) t
      refine ⟨ts.flatMap step, ?_, ?_, ?_, ?_⟩
      · rw [List.map_flatMap, sum_map_flatMap]
        have hmap : ts.map (fun t ↦ ((step t).map (·.op)).sum) =
            ts.map (fun t ↦ opComm (H.groupOp (seq 0)) t.op) :=
          List.map_congr_left fun t _ ↦ hstep_sum t
        rw [hmap]
        have hcomm_list : ∀ l : List (E →L[ℂ] E),
            (l.map (opComm (H.groupOp (seq 0)))).sum = opComm (H.groupOp (seq 0)) l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ihxs => simp [opComm_add_right, ihxs]
        have hcomp : (fun t : SupportedOp H ↦ opComm (H.groupOp (seq 0)) t.op) =
            opComm (H.groupOp (seq 0)) ∘ (·.op) := rfl
        rw [hcomp, ← List.map_map, hcomm_list, hsum, ← nestedCommFin_succ]
      · have hlen_step := length_flatMap_le ts step ((n + 2) * H.k * H.d) fun t ht ↦
          (hstep_len t).trans (Nat.mul_le_mul_right H.d (hsupp t ht))
        calc (ts.flatMap step).length
            ≤ ts.length * ((n + 2) * H.k * H.d) := hlen_step
          _ ≤ (H.L * (H.k * H.d) ^ (n + 1) * (n + 1).factorial) * ((n + 2) * H.k * H.d) :=
              Nat.mul_le_mul_right _ hlen
          _ = H.L * (H.k * H.d) ^ (n + 2) * (n + 2).factorial := by
              rw [Nat.factorial_succ (n + 1), pow_succ]
              ring
      · intro u hu
        rw [List.mem_flatMap] at hu
        obtain ⟨t, ht, hut⟩ := hu
        calc u.supp.card ≤ t.supp.card + H.k := hstep_supp t u hut
          _ ≤ (n + 2) * H.k + H.k := Nat.add_le_add_right (hsupp t ht) H.k
          _ = (n + 3) * H.k := by ring
      · intro u hu
        rw [List.mem_flatMap] at hu
        obtain ⟨t, ht, hut⟩ := hu
        calc ‖u.op‖ ≤ H.J * ‖t.op‖ := hstep_norm t u hut
          _ ≤ H.J * H.J ^ (n + 2) := mul_le_mul_of_nonneg_left (hnorm t ht) H.J_pos.le
          _ = H.J ^ (n + 3) := by ring

/-- Operator norm bound for an order-`n` nested commutator (`n ≥ 1`), matching Table II and
Supplemental Material Section V:
`\|[H_{m_n}, \dots, [H_{m_1}, H_m]\dots]\| \le L (kd)^n n! J^{n+1}`. -/
theorem norm_nestedCommFin_le (H : LocalHamiltonian E V) {n : ℕ} (hn : 1 ≤ n)
    (seq : Fin n → Fin H.M) (m : Fin H.M) :
    ‖nestedCommFin H.groupOp seq m‖ ≤
      (H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) * H.J ^ (n + 1) := by
  obtain ⟨ts, hsum, hlen, _, hnorm⟩ := exists_supportedOp_decomp_nestedCommFin H hn seq m
  rw [← hsum]
  have hlist_norm : ∀ l : List (SupportedOp H),
      (∀ u ∈ l, ‖u.op‖ ≤ H.J ^ (n + 1)) →
        ‖(l.map (·.op)).sum‖ ≤ (l.length : ℝ) * H.J ^ (n + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hl a (List.mem_cons_self ..)
      have ht := ih fun u hu ↦ hl u (List.mem_cons_of_mem a hu)
      calc ‖a.op + (t.map (·.op)).sum‖
          ≤ ‖a.op‖ + ‖(t.map (·.op)).sum‖ := norm_add_le _ _
        _ ≤ H.J ^ (n + 1) + (t.length : ℝ) * H.J ^ (n + 1) := add_le_add ha ht
        _ = ((t.length : ℝ) + 1) * H.J ^ (n + 1) := by ring
  have hlen_cast : (ts.length : ℝ) ≤
      (H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) := by
    exact_mod_cast hlen
  calc ‖(ts.map (·.op)).sum‖
      ≤ (ts.length : ℝ) * H.J ^ (n + 1) := hlist_norm ts hnorm
    _ ≤ ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ)) * H.J ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hlen_cast (pow_nonneg H.J_pos.le _)

/-- Leakage bound for any sum of supported operators whose supports have size `≤ K` and norms
`≤ B`. -/
theorem leakage_list_supportedOp_le (H : LocalHamiltonian E V) (ts : List (SupportedOp H))
    {K : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ u ∈ ts, u.supp.card ≤ K) (hnorm : ∀ u ∈ ts, ‖u.op‖ ≤ B) (Λ Λ' : ℝ) :
    ‖highEnergyProj H.totalOp Λ' * (ts.map (·.op)).sum * lowEnergyProj H.totalOp Λ‖ ≤
      (ts.length : ℝ) * B * Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
        Real.exp (-H.lambda * (Λ' - Λ)) := by
  induction ts with
  | nil =>
    simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [mul_add, add_mul]
    have ha_leak :=
      norm_highEnergyProj_mul_lowEnergyProj_le_of_supp H a.op a.supp a.comm_outside Λ Λ'
    have ha_card : (a.supp.card : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (hsupp a (List.mem_cons_self ..))
    have ha_norm : ‖a.op‖ ≤ B := hnorm a (List.mem_cons_self ..)
    have ha_exp :
        Real.exp (-H.lambda * (Λ' - Λ - 2 * ((a.supp.card : ℝ) * (H.d : ℝ) * H.J))) ≤
        Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
          Real.exp (-H.lambda * (Λ' - Λ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlam := H.lambda_pos.le
      have hd : (0 : ℝ) ≤ H.d := Nat.cast_nonneg _
      have hJ := H.J_pos.le
      have hmul : (a.supp.card : ℝ) * (H.d : ℝ) * H.J ≤ (K : ℝ) * (H.d : ℝ) * H.J := by gcongr
      nlinarith
    have ha_bound :
        ‖highEnergyProj H.totalOp Λ' * a.op * lowEnergyProj H.totalOp Λ‖ ≤
        B * Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
          Real.exp (-H.lambda * (Λ' - Λ)) := by
      calc ‖highEnergyProj H.totalOp Λ' * a.op * lowEnergyProj H.totalOp Λ‖
          ≤ ‖a.op‖ * Real.exp
              (-H.lambda * (Λ' - Λ - 2 * ((a.supp.card : ℝ) * (H.d : ℝ) * H.J))) := ha_leak
        _ ≤ B * (Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
              Real.exp (-H.lambda * (Λ' - Λ))) :=
            mul_le_mul ha_norm ha_exp (Real.exp_pos _).le hB
        _ = B * Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
              Real.exp (-H.lambda * (Λ' - Λ)) := by ring
    have ht_bound := ih (fun u hu ↦ hsupp u (List.mem_cons_of_mem a hu))
      (fun u hu ↦ hnorm u (List.mem_cons_of_mem a hu))
    calc ‖highEnergyProj H.totalOp Λ' * a.op * lowEnergyProj H.totalOp Λ +
            highEnergyProj H.totalOp Λ' * (t.map (·.op)).sum * lowEnergyProj H.totalOp Λ‖
        ≤ ‖highEnergyProj H.totalOp Λ' * a.op * lowEnergyProj H.totalOp Λ‖ +
            ‖highEnergyProj H.totalOp Λ' * (t.map (·.op)).sum * lowEnergyProj H.totalOp Λ‖ :=
          norm_add_le _ _
      _ ≤ B * Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
              Real.exp (-H.lambda * (Λ' - Λ)) +
            (t.length : ℝ) * B * Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
              Real.exp (-H.lambda * (Λ' - Λ)) := add_le_add ha_bound ht_bound
      _ = ((t.length : ℝ) + 1) * B * Real.exp (2 * H.lambda * ((K : ℝ) * (H.d : ℝ) * H.J)) *
            Real.exp (-H.lambda * (Λ' - Λ)) := by ring

/-- Algebraic simplification of `2 * λ * ((n + 1) * k * d * J) = n + 1`. -/
theorem two_mul_lambda_mul_supp_eq (H : LocalHamiltonian E V) (n : ℕ) :
    2 * H.lambda * ((((n + 1) * H.k : ℕ) : ℝ) * (H.d : ℝ) * H.J) = ((n + 1 : ℕ) : ℝ) := by
  rw [H.lambda_eq]
  have hk : (H.k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.k_pos.ne'
  have hd : (H.d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr H.d_pos.ne'
  have hJ : H.J ≠ 0 := H.J_pos.ne'
  push_cast
  field_simp [hk, hd, hJ]

/-- Simplification matching `\ell_n` (Supplemental Material Eq. (20)):
`(L (kd)^n n!) * J^{n+1} * exp(n + 1) = H.ell n`. -/
theorem ell_eq_table_prod (H : LocalHamiltonian E V) (n : ℕ) :
    ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ)) * H.J ^ (n + 1) *
      Real.exp ((n + 1 : ℕ) : ℝ) = H.ell n := by
  rw [H.ell_eq]
  have hexp : Real.exp ((n + 1 : ℕ) : ℝ) = Real.exp 1 ^ n * Real.exp 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_pow, mul_pow, mul_pow, pow_succ]
  ring

/-- Order-`0` leakage bound for a single Hamiltonian group `H_m` when `\Lambda \le \Lambda'`
(used in Supplemental Material Section V Eq. (38)):
`\|\Pi_{>\Lambda'} H_m \Pi_{\le \Lambda}\| \le \ell_0 e^{-\lambda(\Lambda' - \Lambda)}`. -/
theorem leakage_groupOp_le (H : LocalHamiltonian E V) (m : Fin H.M)
    {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') :
    ‖highEnergyProj H.totalOp Λ' * H.groupOp m * lowEnergyProj H.totalOp Λ‖ ≤
      H.ell 0 * Real.exp (-H.lambda * (Λ' - Λ)) := by
  obtain ⟨ts, c, hsum, hlen, hsupp, hnorm⟩ := exists_supportedOp_decomp_groupOp H m
  have hdrop :
      highEnergyProj H.totalOp Λ' * H.groupOp m * lowEnergyProj H.totalOp Λ =
      highEnergyProj H.totalOp Λ' * (ts.map (·.op)).sum * lowEnergyProj H.totalOp Λ := by
    rw [← hsum, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      highEnergyProj_mul_lowEnergyProj_of_le H.isSelfAdjoint_totalOp hΛ, smul_zero, add_zero]
  rw [hdrop]
  have hleak := leakage_list_supportedOp_le H ts H.J_pos.le hsupp hnorm Λ Λ'
  have hexp1 : 2 * H.lambda * ((H.k : ℝ) * (H.d : ℝ) * H.J) = 1 := by
    have := two_mul_lambda_mul_supp_eq H 0
    simpa using this
  rw [hexp1] at hleak
  have hlen_cast : (ts.length : ℝ) ≤ (H.L : ℝ) := Nat.cast_le.mpr hlen
  have hcoeff : (H.L : ℝ) * H.J * Real.exp 1 = H.ell 0 := by
    rw [H.ell_eq]
    simp
    ring
  have hJ : 0 ≤ H.J := H.J_pos.le
  calc ‖highEnergyProj H.totalOp Λ' * (ts.map (·.op)).sum * lowEnergyProj H.totalOp Λ‖
      ≤ (ts.length : ℝ) * H.J * Real.exp 1 * Real.exp (-H.lambda * (Λ' - Λ)) := hleak
    _ ≤ (H.L : ℝ) * H.J * Real.exp 1 * Real.exp (-H.lambda * (Λ' - Λ)) := by
        gcongr
    _ = H.ell 0 * Real.exp (-H.lambda * (Λ' - Λ)) := by rw [hcoeff]

/-- Single nested-commutator leakage bound (Supplemental Material Eqs. (19)–(20)):
for any `n ≥ 1`, `\|\Pi_{>\Lambda'} [H_{m_n}, \dots, [H_{m_1}, H_m]\dots] \Pi_{\le \Lambda}\|`
is at most `\ell_n e^{-\lambda(\Lambda' - \Lambda)}`. -/
theorem leakage_nestedCommFin_le (H : LocalHamiltonian E V) {n : ℕ} (hn : 1 ≤ n)
    (seq : Fin n → Fin H.M) (m : Fin H.M) (Λ Λ' : ℝ) :
    ‖highEnergyProj H.totalOp Λ' * nestedCommFin H.groupOp seq m * lowEnergyProj H.totalOp Λ‖ ≤
      H.ell n * Real.exp (-H.lambda * (Λ' - Λ)) := by
  obtain ⟨ts, hsum, hlen, hsupp, hnorm⟩ := exists_supportedOp_decomp_nestedCommFin H hn seq m
  rw [← hsum]
  have hleak := leakage_list_supportedOp_le H ts (pow_nonneg H.J_pos.le _) hsupp hnorm Λ Λ'
  rw [two_mul_lambda_mul_supp_eq H n] at hleak
  have hlen_cast : (ts.length : ℝ) ≤
      (H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) := by
    exact_mod_cast hlen
  have hJ : 0 ≤ H.J := H.J_pos.le
  calc ‖highEnergyProj H.totalOp Λ' * (ts.map (·.op)).sum * lowEnergyProj H.totalOp Λ‖
      ≤ (ts.length : ℝ) * H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) *
          Real.exp (-H.lambda * (Λ' - Λ)) := hleak
    _ ≤ ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ)) *
          H.J ^ (n + 1) * Real.exp ((n + 1 : ℕ) : ℝ) * Real.exp (-H.lambda * (Λ' - Λ)) := by
        gcongr
    _ = H.ell n * Real.exp (-H.lambda * (Λ' - Λ)) := by rw [ell_eq_table_prod]

/-- Unified single nested-commutator leakage bound covering both `n = 0` and `n ≥ 1`
whenever `\Lambda \le \Lambda'`. -/
theorem leakage_nestedCommFin_le_of_le (H : LocalHamiltonian E V) (n : ℕ)
    (seq : Fin n → Fin H.M) (m : Fin H.M) {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') :
    ‖highEnergyProj H.totalOp Λ' * nestedCommFin H.groupOp seq m * lowEnergyProj H.totalOp Λ‖ ≤
      H.ell n * Real.exp (-H.lambda * (Λ' - Λ)) := by
  cases n with
  | zero =>
    rw [nestedCommFin_zero]
    exact leakage_groupOp_le H m hΛ
  | succ n =>
    exact leakage_nestedCommFin_le H (Nat.succ_pos n) seq m Λ Λ'

/-- Cartesian product of two lists of supported operators multiplies their sums, lengths, norms,
and adds their support sizes. -/
private theorem exists_supportedOp_list_mul (H : LocalHamiltonian E V)
    (ts₁ ts₂ : List (SupportedOp H)) {K₁ K₂ : ℕ} {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hs₁ : ∀ u ∈ ts₁, u.supp.card ≤ K₁) (hn₁ : ∀ u ∈ ts₁, ‖u.op‖ ≤ B₁)
    (hs₂ : ∀ u ∈ ts₂, u.supp.card ≤ K₂) (hn₂ : ∀ u ∈ ts₂, ‖u.op‖ ≤ B₂) :
    ∃ ts : List (SupportedOp H),
      (ts.map (·.op)).sum = (ts₁.map (·.op)).sum * (ts₂.map (·.op)).sum ∧
      ts.length ≤ ts₁.length * ts₂.length ∧
      (∀ u ∈ ts, u.supp.card ≤ K₁ + K₂) ∧
      (∀ u ∈ ts, ‖u.op‖ ≤ B₁ * B₂) := by
  have hinner : ∀ (a : SupportedOp H) (l : List (SupportedOp H)),
      ((l.map (fun b ↦ a.mul b)).map (·.op)).sum = a.op * (l.map (·.op)).sum := by
    intro a l
    induction l with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      rfl
  have houter : ∀ (l₁ l₂ : List (SupportedOp H)),
      (l₁.map fun a ↦ a.op * (l₂.map (·.op)).sum).sum =
      (l₁.map (·.op)).sum * (l₂.map (·.op)).sum := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp
    | cons a as ih => simp [add_mul, ih]
  refine ⟨ts₁.flatMap (fun a ↦ ts₂.map (fun b ↦ a.mul b)), ?_, ?_, ?_, ?_⟩
  · rw [List.map_flatMap, sum_map_flatMap]
    rw [List.map_congr_left (fun a _ ↦ hinner a ts₂)]
    exact houter ts₁ ts₂
  · have := length_flatMap_le ts₁ (fun a ↦ ts₂.map (fun b ↦ a.mul b)) ts₂.length
      fun _ _ ↦ by simp
    exact this
  · intro u hu
    rw [List.mem_flatMap] at hu
    obtain ⟨a, ha, hub⟩ := hu
    rw [List.mem_map] at hub
    obtain ⟨b, hb, rfl⟩ := hub
    exact (a.card_supp_mul_le b).trans (Nat.add_le_add (hs₁ a ha) (hs₂ b hb))
  · intro u hu
    rw [List.mem_flatMap] at hu
    obtain ⟨a, ha, hub⟩ := hu
    rw [List.mem_map] at hub
    obtain ⟨b, hb, rfl⟩ := hub
    exact (a.norm_mul_le b).trans (mul_le_mul (hn₁ a ha) (hn₂ b hb) (norm_nonneg _) hB₁)

/-- Specification of a single nested commutator `(n, seq, m)` of order `n ≥ 1`. -/
structure NestedCommSpec (M : ℕ) where
  /-- Commutator nesting depth `n`. -/
  order : ℕ
  /-- Positivity `1 ≤ order`. -/
  order_pos : 1 ≤ order
  /-- Outer Hamiltonian group indices `(m_n, \dots, m_1)`. -/
  seq : Fin order → Fin M
  /-- Innermost Hamiltonian group index `m`. -/
  base : Fin M

/-- Evaluate a `NestedCommSpec` on a local Hamiltonian `H`. -/
def NestedCommSpec.eval (H : LocalHamiltonian E V) (spec : NestedCommSpec H.M) : E →L[ℂ] E :=
  nestedCommFin H.groupOp spec.seq spec.base

/-- Product decomposition for a non-empty list of nested commutators of orders `n_1, \dots, n_j`:
the product decomposes into at most `\prod_r (L (kd)^{n_r} n_r!)` supported operators, each with
support size at most `\sum_r (n_r + 1) k` and norm at most `\prod_r J^{n_r + 1}`. -/
theorem exists_supportedOp_decomp_prod_nestedComm (H : LocalHamiltonian E V)
    (specs : List (NestedCommSpec H.M)) (hne : specs ≠ []) :
    ∃ ts : List (SupportedOp H),
      (ts.map (·.op)).sum = (specs.map (fun s ↦ s.eval H)).prod ∧
      ts.length ≤ (specs.map fun s ↦ H.L * (H.k * H.d) ^ s.order * s.order.factorial).prod ∧
      (∀ u ∈ ts, u.supp.card ≤ (specs.map fun s ↦ (s.order + 1) * H.k).sum) ∧
      (∀ u ∈ ts, ‖u.op‖ ≤ (specs.map fun s ↦ H.J ^ (s.order + 1)).prod) := by
  induction specs with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    obtain ⟨ts₁, hsum₁, hlen₁, hsupp₁, hnorm₁⟩ :=
      exists_supportedOp_decomp_nestedCommFin H s.order_pos s.seq s.base
    cases rest with
    | nil =>
      refine ⟨ts₁, ?_, ?_, ?_, ?_⟩
      · simpa [NestedCommSpec.eval] using hsum₁
      · simpa using hlen₁
      · simpa using hsupp₁
      · simpa using hnorm₁
    | cons s₂ rest' =>
      obtain ⟨ts₂, hsum₂, hlen₂, hsupp₂, hnorm₂⟩ := ih (List.cons_ne_nil s₂ rest')
      obtain ⟨ts, hsum, hlen, hsupp, hnorm⟩ :=
        exists_supportedOp_list_mul H ts₁ ts₂ (pow_nonneg H.J_pos.le _)
          hsupp₁ hnorm₁ hsupp₂ hnorm₂
      refine ⟨ts, ?_, ?_, ?_, ?_⟩
      · simpa [NestedCommSpec.eval, hsum₁, hsum₂] using hsum
      · simpa only [List.map_cons, List.prod_cons] using hlen.trans (Nat.mul_le_mul hlen₁ hlen₂)
      · simpa only [List.map_cons, List.sum_cons] using hsupp
      · simpa only [List.map_cons, List.prod_cons] using hnorm

/-- Algebraic product identity matching the product of `\ell_{n_r}` factors in Eq. (22). -/
private theorem prod_ell_eq (H : LocalHamiltonian E V) (specs : List (NestedCommSpec H.M)) :
    (((specs.map fun s ↦ H.L * (H.k * H.d) ^ s.order * s.order.factorial).prod : ℕ) : ℝ) *
      (specs.map fun s ↦ H.J ^ (s.order + 1)).prod *
      Real.exp (2 * H.lambda *
        ((((specs.map fun s ↦ (s.order + 1) * H.k).sum : ℕ) : ℝ) * (H.d : ℝ) * H.J)) =
    (specs.map fun s ↦ H.ell s.order).prod := by
  induction specs with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hcast_mul :
        (((H.L * (H.k * H.d) ^ s.order * s.order.factorial) *
          (rest.map fun t ↦ H.L * (H.k * H.d) ^ t.order * t.order.factorial).prod : ℕ) : ℝ) =
        ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ s.order * (s.order.factorial : ℝ)) *
          ((rest.map fun t ↦ H.L * (H.k * H.d) ^ t.order * t.order.factorial).prod : ℕ) := by
      push_cast
      rfl
    have hcast_sum :
        ((((s.order + 1) * H.k + (rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ)) =
        (((s.order + 1) * H.k : ℕ) : ℝ) +
          (((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ) :=
      Nat.cast_add _ _
    have harg :
        2 * H.lambda * ((((s.order + 1) * H.k : ℕ) : ℝ) +
          (((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ)) * (H.d : ℝ) * H.J =
        ((s.order + 1 : ℕ) : ℝ) +
          2 * H.lambda * ((((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ) *
            (H.d : ℝ) * H.J) := by
      have h1 := two_mul_lambda_mul_supp_eq H s.order
      linarith [show 2 * H.lambda * ((((s.order + 1) * H.k : ℕ) : ℝ) +
            (((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ)) * (H.d : ℝ) * H.J =
          2 * H.lambda * ((((s.order + 1) * H.k : ℕ) : ℝ) * (H.d : ℝ) * H.J) +
          2 * H.lambda * ((((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ) *
            (H.d : ℝ) * H.J) by ring]
    rw [hcast_mul, hcast_sum]
    have harg' :
        2 * H.lambda *
          (((((s.order + 1) * H.k : ℕ) : ℝ) +
            (((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ)) * (H.d : ℝ) * H.J) =
        ((s.order + 1 : ℕ) : ℝ) +
          2 * H.lambda * ((((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ) *
            (H.d : ℝ) * H.J) := by
      linarith [harg]
    rw [harg', Real.exp_add]
    calc ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ s.order * (s.order.factorial : ℝ)) *
            ((rest.map fun t ↦ H.L * (H.k * H.d) ^ t.order * t.order.factorial).prod : ℕ) *
            (H.J ^ (s.order + 1) * (rest.map fun t ↦ H.J ^ (t.order + 1)).prod) *
            (Real.exp ((s.order + 1 : ℕ) : ℝ) *
              Real.exp (2 * H.lambda *
                ((((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ) * (H.d : ℝ) * H.J)))
        = (((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ s.order * (s.order.factorial : ℝ)) *
            H.J ^ (s.order + 1) * Real.exp ((s.order + 1 : ℕ) : ℝ)) *
            ((((rest.map fun t ↦ H.L * (H.k * H.d) ^ t.order * t.order.factorial).prod : ℕ) : ℝ) *
              (rest.map fun t ↦ H.J ^ (t.order + 1)).prod *
              Real.exp (2 * H.lambda *
                ((((rest.map fun t ↦ (t.order + 1) * H.k).sum : ℕ) : ℝ) * (H.d : ℝ) * H.J))) := by
          ring
      _ = H.ell s.order * (rest.map fun t ↦ H.ell t.order).prod := by
          rw [ell_eq_table_prod, ih]

/-- Multiplicative leakage bound for a product of nested commutators (Supplemental Material
Eq. (22)): `\|\Pi_{>\Lambda'} C_1 \cdots C_j \Pi_{\le \Lambda}\|` is at most
`(\prod_r \ell_{n_r}) e^{-\lambda(\Lambda' - \Lambda)}`. -/
theorem leakage_prod_nestedCommFin_le (H : LocalHamiltonian E V)
    (specs : List (NestedCommSpec H.M)) (hne : specs ≠ []) (Λ Λ' : ℝ) :
    ‖highEnergyProj H.totalOp Λ' * (specs.map fun s ↦ s.eval H).prod *
        lowEnergyProj H.totalOp Λ‖ ≤
      (specs.map fun s ↦ H.ell s.order).prod * Real.exp (-H.lambda * (Λ' - Λ)) := by
  obtain ⟨ts, hsum, hlen, hsupp, hnorm⟩ := exists_supportedOp_decomp_prod_nestedComm H specs hne
  rw [← hsum]
  have hB : 0 ≤ (specs.map fun s ↦ H.J ^ (s.order + 1)).prod :=
    List.prod_nonneg fun x hx ↦ by
      rw [List.mem_map] at hx
      obtain ⟨t, _, rfl⟩ := hx
      exact pow_nonneg H.J_pos.le _
  have hleak := leakage_list_supportedOp_le H ts hB hsupp hnorm Λ Λ'
  have hlen_cast : (ts.length : ℝ) ≤
      ((specs.map fun s ↦ H.L * (H.k * H.d) ^ s.order * s.order.factorial).prod : ℕ) :=
    Nat.cast_le.mpr hlen
  calc ‖highEnergyProj H.totalOp Λ' * (ts.map (·.op)).sum * lowEnergyProj H.totalOp Λ‖
      ≤ (ts.length : ℝ) * (specs.map fun s ↦ H.J ^ (s.order + 1)).prod *
          Real.exp (2 * H.lambda *
            ((((specs.map fun s ↦ (s.order + 1) * H.k).sum : ℕ) : ℝ) * (H.d : ℝ) * H.J)) *
          Real.exp (-H.lambda * (Λ' - Λ)) := hleak
    _ ≤ ((specs.map fun s ↦ H.L * (H.k * H.d) ^ s.order * s.order.factorial).prod : ℕ) *
          (specs.map fun s ↦ H.J ^ (s.order + 1)).prod *
          Real.exp (2 * H.lambda *
            ((((specs.map fun s ↦ (s.order + 1) * H.k).sum : ℕ) : ℝ) * (H.d : ℝ) * H.J)) *
          Real.exp (-H.lambda * (Λ' - Λ)) := by gcongr
    _ = (specs.map fun s ↦ H.ell s.order).prod * Real.exp (-H.lambda * (Λ' - Λ)) := by
        rw [prod_ell_eq]

end Papers.arxiv_2402_10362
