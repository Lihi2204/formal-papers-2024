module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.NetworkDecompLocality

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ball-Carving Primitives, Sequential Template, and Single-Step Locality (Section 3)

This module develops the Ghaffari–Kuhn–Maus ball-carving primitives used in Theorem 2
(`theorem:OnePlusEpsInLOCAL`) of arXiv:2402.13985: canonical edge-set codes, bounded-ID `BallIso`
bridging, ball-carving step definitions, sequential feasibility and `(1 + ε)`-approximation
(`carveList_correct`), cluster isolation (`carveList_filter_cluster`), and single-step `BallIso`
transport (`carveAt_ballIso`).
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### 1. Canonical Edge-Set Codes and Bounded-ID `BallIso` Bridge -/

section CanonicalCodes

/-- Canonical natural-number key of an undirected edge `e : Sym2 V` under `id : V → ℕ`. -/
@[expose] def edgeKey {V : Type*} (id : V → ℕ) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun x y => Nat.pair (min (id x) (id y)) (max (id x) (id y)),
    fun x y => by simp [min_comm, max_comm]⟩ e

/-- When `id` is injective, `edgeKey id` is injective on `Sym2 V`. -/
theorem edgeKey_injective {V : Type*} {id : V → ℕ} (hid : Function.Injective id) :
    Function.Injective (edgeKey id) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with
    | _ x₂ y₂ =>
      simp only [edgeKey, Sym2.lift_mk] at h
      have hp := Nat.pair_eq_pair.mp h
      rw [Sym2.eq_iff]
      rcases le_total (id x₁) (id y₁) with h1 | h1 <;>
        rcases le_total (id x₂) (id y₂) with h2 | h2
      · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at hp
        exact Or.inl ⟨hid hp.1, hid hp.2⟩
      · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at hp
        exact Or.inr ⟨hid hp.1, hid hp.2⟩
      · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at hp
        exact Or.inr ⟨hid hp.2, hid hp.1⟩
      · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at hp
        exact Or.inl ⟨hid hp.2, hid hp.1⟩

/-- Binary encoding `∑ k ∈ T, 2 ^ k` of a finite set of natural numbers. -/
@[expose] def finsetNatCode (T : Finset ℕ) : ℕ :=
  ∑ k ∈ T, 2 ^ k

private lemma sum_two_pow_range (m : ℕ) : ∑ k ∈ Finset.range m, 2 ^ k + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

/-- `finsetNatCode` is injective on `Finset ℕ`. -/
theorem finsetNatCode_injective : Function.Injective finsetNatCode := by
  intro A B h
  by_contra hne
  let D := symmDiff A B
  have hDne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  let m := D.max' hDne
  have hm : m ∈ D := Finset.max'_mem D hDne
  have hlt : ∀ x ∈ D, x ≤ m := fun x hx => Finset.le_max' D x hx
  have hsplit : ∀ S : Finset ℕ, finsetNatCode S = finsetNatCode (S ∩ (A ∩ B)) +
      finsetNatCode (S \ (A ∩ B)) := by
    intro S
    unfold finsetNatCode
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _).symm]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA : A ∩ (A ∩ B) = A ∩ B := Finset.inter_eq_right.mpr Finset.inter_subset_left
  have hB : B ∩ (A ∩ B) = A ∩ B := Finset.inter_eq_right.mpr Finset.inter_subset_right
  have hdiff_eq : finsetNatCode (A \ (A ∩ B)) = finsetNatCode (B \ (A ∩ B)) := by
    have h1 := hsplit A; rw [hA] at h1
    have h2 := hsplit B; rw [hB] at h2
    omega
  have hsub_A : A \ (A ∩ B) = A \ B := by ext x; simp
  have hsub_B : B \ (A ∩ B) = B \ A := by ext x; simp
  rw [hsub_A, hsub_B] at hdiff_eq
  have hbound : ∀ S : Finset ℕ, (∀ x ∈ S, x < m) → finsetNatCode S < 2 ^ m := by
    intro S hS
    have hsub : S ⊆ Finset.range m := fun x hx => Finset.mem_range.mpr (hS x hx)
    have hle : finsetNatCode S ≤ ∑ k ∈ Finset.range m, 2 ^ k :=
      Finset.sum_le_sum_of_subset hsub
    have hr := sum_two_pow_range m
    omega
  rcases Finset.mem_symmDiff.mp hm with ⟨hmA, hmB⟩ | ⟨hmB, hmA⟩
  · have hge : 2 ^ m ≤ finsetNatCode (A \ B) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hmA, hmB⟩)
    have hltB : finsetNatCode (B \ A) < 2 ^ m := hbound (B \ A) fun x hx => by
      have hxD : x ∈ D := Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))
      have hxm : x ≤ m := hlt x hxD
      have hxne : x ≠ m := fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ hmA)
      omega
    omega
  · have hge : 2 ^ m ≤ finsetNatCode (B \ A) :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hmB, hmA⟩)
    have hltA : finsetNatCode (A \ B) < 2 ^ m := hbound (A \ B) fun x hx => by
      have hxD : x ∈ D := Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
      have hxm : x ≤ m := hlt x hxD
      have hxne : x ≠ m := fun heq => (Finset.mem_sdiff.mp hx).2 (heq ▸ hmB)
      omega
    omega

/-- Canonical integer code of an edge subset `S : Finset (Sym2 V)` under `id : V → ℕ`. -/
@[expose] def edgeSetCode {V : Type*} (id : V → ℕ) (S : Finset (Sym2 V)) : ℕ :=
  finsetNatCode (S.image (edgeKey id))

/-- When `id` is injective, `edgeSetCode id` is injective on `Finset (Sym2 V)`. -/
theorem edgeSetCode_injective {V : Type*} {id : V → ℕ} (hid : Function.Injective id) :
    Function.Injective (edgeSetCode id) := by
  intro S₁ S₂ h
  have himg := finsetNatCode_injective h
  exact Finset.image_injective (edgeKey_injective hid) himg

/-- Bounded-ID variant of `localProtocol_of_ballIso`: converts a graph function that is `BallIso T`-
invariant on graphs with `b`-bit IDs (`id v < 2 ^ b`) into a genuine `T`-round `LocalProtocol`. -/
theorem localProtocol_of_ballIso_bounded.{u} {Input Out : Type} [Inhabited Input] [Inhabited Out]
    (b T : ℕ)
    (F : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (V → ℕ) → (V → Input) → V → Out)
    (F0 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (V → ℕ) → (V → Input) → V → Out)
    (hF : ∀ {V₁ : Type u} [Fintype V₁] [DecidableEq V₁] {V₂ : Type} [Fintype V₂] [DecidableEq V₂]
      (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (id₁ : V₁ → ℕ) (inp₁ : V₁ → Input) (u₁ : V₁)
      (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (id₂ : V₂ → ℕ) (inp₂ : V₂ → Input) (u₂ : V₂),
      Function.Injective id₁ → Function.Injective id₂ →
      (∀ v, id₁ v < 2 ^ b) → (∀ v, id₂ v < 2 ^ b) →
      BallIso T G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂ →
      F G₁ id₁ inp₁ u₁ = F0 G₂ id₂ inp₂ u₂) :
    ∃ (P : LocalProtocol ℕ Input (BallView Input) (BallView Input) Out),
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b)
        (inp : V → Input) (u : V),
        P.run G id inp T u = F G id inp u := by
  let P : LocalProtocol ℕ Input (BallView Input) (BallView Input) Out :=
    { init := (ballGatherProtocol Input).init
      send := (ballGatherProtocol Input).send
      recv := (ballGatherProtocol Input).recv
      output := fun bv =>
        if h : bv.center ∈ bv.verts then
          F0 bv.toGraph Subtype.val (fun x => (bv.inputs x.1).getD default) ⟨bv.center, h⟩
        else
          default }
  refine ⟨P, ?_⟩
  intro V _ _ G _ id hid hid_lt inp u
  have hst : ∀ r v, P.state G id inp r v = (ballGatherProtocol Input).state G id inp r v :=
    LocalProtocol.state_eq_of_eq_transitions P (ballGatherProtocol Input) G id inp inp
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  rw [LocalProtocol.run_eq, hst T u]
  let bv := (ballGatherProtocol Input).state G id inp T u
  have hspec := ballGather_state_spec G hid inp T u
  have hu : bv.center ∈ bv.verts := by
    rw [hspec.1, hspec.2.2.1]; exact ⟨u, by simp, rfl⟩
  have hbv_lt : ∀ x : {x : ℕ // x ∈ bv.verts}, x.1 < 2 ^ b := by
    intro x
    obtain ⟨w, _, hw⟩ := (hspec.2.2.1 x.1).mp x.2
    exact hw ▸ hid_lt w
  change (if h : bv.center ∈ bv.verts then
      F0 bv.toGraph Subtype.val (fun x => (bv.inputs x.1).getD default) ⟨bv.center, h⟩
    else default) = F G id inp u
  simp only [hu, ↓reduceDIte]
  exact (hF G id inp u bv.toGraph Subtype.val
    (fun x => (bv.inputs x.1).getD default) ⟨bv.center, hu⟩
    hid Subtype.val_injective hid_lt hbv_lt (ballGather_ballIso G hid inp T u)).symm

end CanonicalCodes

/-! ### 2. Ball-Carving Primitives and Sequential Template -/

section BallCarving

/-- Maximum number of radius doublings `J_max` in ball carving for `b`-bit IDs, max integer edge
weight `W`, and approximation parameter `ε > 0`. -/
@[expose] noncomputable def carveJMax (b W : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (1 / min ε 1) * (2 * b + Nat.clog 2 (W + 1) + 1)

/-- Maximum carving radius `R_carve = 2 * J_max + 1`. -/
@[expose] noncomputable def carveRMax (b W : ℕ) (ε : ℝ) : ℕ :=
  2 * carveJMax b W ε + 1

/-- Formula for `carveRMax`. -/
theorem carveRMax_eq (b W : ℕ) (ε : ℝ) : carveRMax b W ε = 2 * carveJMax b W ε + 1 := rfl

/-- Power-graph distance parameter `R_pow = 2 * R_carve + 3`. -/
@[expose] noncomputable def carveRPow (b W : ℕ) (ε : ℝ) : ℕ :=
  2 * carveRMax b W ε + 3

/-- Formula for `carveRPow`. -/
theorem carveRPow_eq (b W : ℕ) (ε : ℝ) : carveRPow b W ε = 2 * carveRMax b W ε + 3 := rfl

/-- Per-color-phase locality radius `D_phase = 6 * b ^ 3 * R_pow + 2 * (R_carve + 1)`. -/
@[expose] noncomputable def carvePhaseDiam (b W : ℕ) (ε : ℝ) : ℕ :=
  6 * b ^ 3 * carveRPow b W ε + 2 * (carveRMax b W ε + 1)

/-- Formula for `carvePhaseDiam`. -/
theorem carvePhaseDiam_eq (b W : ℕ) (ε : ℝ) :
    carvePhaseDiam b W ε = 6 * b ^ 3 * carveRPow b W ε + 2 * (carveRMax b W ε + 1) := rfl

/-- Total `LOCAL` round complexity of Theorem 2 (`theorem:OnePlusEpsInLOCAL`). -/
@[expose] noncomputable def carveTotalRounds (b W : ℕ) (ε : ℝ) : ℕ :=
  carveRPow b W ε * (rgRadius b + 1) + (b + 1) * (carvePhaseDiam b W ε + 1)

/-- Formula for `carveTotalRounds`. -/
theorem carveTotalRounds_eq (b W : ℕ) (ε : ℝ) :
    carveTotalRounds b W ε =
      carveRPow b W ε * (rgRadius b + 1) + (b + 1) * (carvePhaseDiam b W ε + 1) := rfl

/-- Explicit polynomial bound on `carveTotalRounds b W ε` for `1 ≤ b`. -/
theorem carveTotalRounds_le {b W : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    carveTotalRounds b W ε ≤
      2000 * b ^ 7 * Nat.ceil (1 / min ε 1) * (2 * b + Nat.clog 2 (W + 1) + 1) := by
  have hmin_le : min ε 1 ≤ 1 := min_le_right ε 1
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hM : 1 ≤ Nat.ceil (1 / min ε 1) := by
    have : (1 : ℝ) ≤ 1 / min ε 1 := (one_le_div hmin_pos).mpr hmin_le
    exact_mod_cast this.trans (Nat.le_ceil _)
  set M := Nat.ceil (1 / min ε 1)
  set L := 2 * b + Nat.clog 2 (W + 1) + 1
  have hL : 1 ≤ L := by omega
  have hJ : carveJMax b W ε = M * L := rfl
  have hML : 1 ≤ M * L := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hRmax : carveRMax b W ε ≤ 3 * (M * L) := by
    unfold carveRMax; rw [hJ]; omega
  have hRpow : carveRPow b W ε ≤ 9 * (M * L) := by
    unfold carveRPow; omega
  have hrg : rgRadius b + 1 ≤ 55 * b ^ 7 := by
    have := rgRadius_le hb
    have hb7 : 1 ≤ b ^ 7 := one_le_pow₀ hb
    omega
  have hb3 : 1 ≤ b ^ 3 := one_le_pow₀ hb
  have hML_b3 : M * L ≤ b ^ 3 * (M * L) := Nat.le_mul_of_pos_left _ (by omega)
  have hD : carvePhaseDiam b W ε + 1 ≤ 63 * b ^ 3 * (M * L) := by
    unfold carvePhaseDiam
    have hmul : 6 * b ^ 3 * carveRPow b W ε ≤ 6 * b ^ 3 * (9 * (M * L)) :=
      Nat.mul_le_mul_left _ hRpow
    have hadd : 2 * (carveRMax b W ε + 1) + 1 ≤ 9 * (M * L) := by omega
    have hadd' : 9 * (M * L) ≤ 9 * (b ^ 3 * (M * L)) := Nat.mul_le_mul_left 9 hML_b3
    have hcomb : 6 * b ^ 3 * (9 * (M * L)) + 9 * (b ^ 3 * (M * L)) = 63 * b ^ 3 * (M * L) := by
      ring
    omega
  have h1 : carveRPow b W ε * (rgRadius b + 1) ≤ (9 * (M * L)) * (55 * b ^ 7) :=
    Nat.mul_le_mul hRpow hrg
  have h2 : (b + 1) * (carvePhaseDiam b W ε + 1) ≤ (2 * b) * (63 * b ^ 3 * (M * L)) :=
    Nat.mul_le_mul (by omega) hD
  have hb4_le : b ^ 4 ≤ b ^ 7 := Nat.pow_le_pow_right hb (by omega)
  unfold carveTotalRounds
  have h2' : (2 * b) * (63 * b ^ 3 * (M * L)) ≤ 126 * b ^ 7 * (M * L) := by
    calc (2 * b) * (63 * b ^ 3 * (M * L)) = 126 * b ^ 4 * (M * L) := by ring
      _ ≤ 126 * b ^ 7 * (M * L) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb4_le)
  have hsum : (9 * (M * L)) * (55 * b ^ 7) + 126 * b ^ 7 * (M * L) = 621 * b ^ 7 * (M * L) := by
    ring
  have hfin : 621 * b ^ 7 * (M * L) ≤ 2000 * b ^ 7 * M * L := by
    have : 2000 * b ^ 7 * M * L = 2000 * b ^ 7 * (M * L) := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega

/-- Active edges of `A` with both endpoints in the closed `r`-ball around `v` in `G`. -/
@[expose] noncomputable def ballEdges {V : Type*}
    (G : SimpleGraph V) (A : Finset (Sym2 V)) (v : V) (r : ℕ) : Finset (Sym2 V) :=
  let _ := Classical.decPred (fun e : Sym2 V => ∀ x ∈ e, G.edist v x ≤ (r : ℕ∞))
  A.filter fun e => ∀ x ∈ e, G.edist v x ≤ (r : ℕ∞)

/-- Membership characterization of `ballEdges`. -/
@[simp] theorem mem_ballEdges_iff {V : Type*}
    {G : SimpleGraph V} {A : Finset (Sym2 V)} {v : V} {r : ℕ} {e : Sym2 V} :
    e ∈ ballEdges G A v r ↔ e ∈ A ∧ ∀ x ∈ e, G.edist v x ≤ (r : ℕ∞) := by
  simp [ballEdges]

/-- `ballEdges G A v r` is a subset of `A`. -/
theorem ballEdges_subset {V : Type*}
    (G : SimpleGraph V) (A : Finset (Sym2 V)) (v : V) (r : ℕ) :
    ballEdges G A v r ⊆ A := fun _ h => (mem_ballEdges_iff.mp h).1

/-- Triangles of the active subgraph `A` that have at least one edge in `ballEdges G A v r`. -/
@[expose] noncomputable def ballTriangles {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset (Sym2 V)) (v : V) (r : ℕ) :
    Finset (Finset V) :=
  let _ := Classical.decPred (fun t : Finset V =>
    (∀ u ∈ t, ∀ w ∈ t, u ≠ w → s(u, w) ∈ A) ∧
    (∃ e ∈ ballEdges G A v r, EdgeCoversTriangle e t))
  (G.cliqueFinset 3).filter fun t =>
    (∀ u ∈ t, ∀ w ∈ t, u ≠ w → s(u, w) ∈ A) ∧
    (∃ e ∈ ballEdges G A v r, EdgeCoversTriangle e t)

/-- Membership characterization of `ballTriangles`. -/
@[simp] theorem mem_ballTriangles_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset (Sym2 V)} {v : V} {r : ℕ}
    {t : Finset V} :
    t ∈ ballTriangles G A v r ↔
      t ∈ G.cliqueFinset 3 ∧
      (∀ u ∈ t, ∀ w ∈ t, u ≠ w → s(u, w) ∈ A) ∧
      (∃ e ∈ ballEdges G A v r, EdgeCoversTriangle e t) := by
  simp only [ballTriangles, Finset.mem_filter]

/-- Every vertex of a triangle in `ballTriangles G A v r` lies in `B_G(v, r + 1)`. -/
theorem mem_ball_succ_of_mem_ballTriangles {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset (Sym2 V)} {v : V} {r : ℕ}
    {t : Finset V} (ht : t ∈ ballTriangles G A v r) {x : V} (hx : x ∈ t) :
    G.edist v x ≤ ((r + 1 : ℕ) : ℕ∞) := by
  rw [mem_ballTriangles_iff] at ht
  have hcl : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp ht.1
  obtain ⟨e, heB, hecov⟩ := ht.2.2
  rw [mem_ballEdges_iff] at heB
  induction e using Sym2.ind with
  | _ a b =>
    have ha_t : a ∈ t := (edgeCoversTriangle_mk_iff.mp hecov).1
    have ha_d : G.edist v a ≤ (r : ℕ∞) := heB.2 a (by simp)
    by_cases hxa : x = a
    · subst hxa; exact ha_d.trans (by exact_mod_cast Nat.le_succ r)
    · have hadj : G.Adj a x := hcl.1 ha_t hx (Ne.symm hxa)
      calc G.edist v x ≤ G.edist v a + G.edist a x := G.edist_triangle
        _ ≤ (r : ℕ∞) + 1 := add_le_add ha_d (le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj))
        _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- Valid edge covers of `ballTriangles G A v r` using edges from `ballEdges G A v (r + 1)`. -/
@[expose] noncomputable def validBallCovers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset (Sym2 V)) (v : V) (r : ℕ) :
    Finset (Finset (Sym2 V)) :=
  let _ := Classical.decPred (fun C : Finset (Sym2 V) =>
    ∀ t ∈ ballTriangles G A v r, ∃ e ∈ C, EdgeCoversTriangle e t)
  (ballEdges G A v (r + 1)).powerset.filter fun C =>
    ∀ t ∈ ballTriangles G A v r, ∃ e ∈ C, EdgeCoversTriangle e t

/-- Membership characterization of `validBallCovers`. -/
@[simp] theorem mem_validBallCovers_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset (Sym2 V)} {v : V} {r : ℕ}
    {C : Finset (Sym2 V)} :
    C ∈ validBallCovers G A v r ↔
      C ⊆ ballEdges G A v (r + 1) ∧
      ∀ t ∈ ballTriangles G A v r, ∃ e ∈ C, EdgeCoversTriangle e t := by
  simp only [validBallCovers, Finset.mem_filter, Finset.mem_powerset]

/-- `ballEdges G A v (r + 1)` is always a valid ball cover of `ballTriangles G A v r`. -/
theorem ballEdges_succ_mem_validBallCovers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset (Sym2 V)) (v : V) (r : ℕ) :
    ballEdges G A v (r + 1) ∈ validBallCovers G A v r := by
  rw [mem_validBallCovers_iff]
  refine ⟨Finset.Subset.rfl, fun t ht => ?_⟩
  rw [mem_ballTriangles_iff] at ht
  obtain ⟨e, heB, hecov⟩ := ht.2.2
  rw [mem_ballEdges_iff] at heB
  refine ⟨e, mem_ballEdges_iff.mpr ⟨heB.1, fun x hx =>
    (heB.2 x hx).trans (by exact_mod_cast Nat.le_succ r)⟩, hecov⟩

/-- Weight `∑ e ∈ C, w e` of a finite edge subset `C` under integer weights `w : Sym2 V → ℕ`. -/
@[expose] def natEdgeWeight {V : Type*} (w : Sym2 V → ℕ) (C : Finset (Sym2 V)) : ℕ :=
  ∑ e ∈ C, w e

/-- Under unit weights, `natEdgeWeight (fun _ => 1) C = C.card`. -/
@[simp] theorem natEdgeWeight_one {V : Type*} (C : Finset (Sym2 V)) :
    natEdgeWeight (fun _ => 1) C = C.card := by
  simp [natEdgeWeight]

/-- Optimal weight `g_A(v, r)` of a cover of `ballTriangles G A v r`. -/
@[expose] noncomputable def ballOptWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (A : Finset (Sym2 V))
    (v : V) (r : ℕ) : ℕ :=
  ((validBallCovers G A v r).image (natEdgeWeight w)).min'
    ⟨_, Finset.mem_image.mpr ⟨_, ballEdges_succ_mem_validBallCovers G A v r, rfl⟩⟩

/-- Canonical minimum-weight cover of `ballTriangles G A v r` (breaking ties uniquely by
`edgeSetCode id`). -/
@[expose] noncomputable def ballOptCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (A : Finset (Sym2 V))
    (v : V) (r : ℕ) : Finset (Sym2 V) :=
  let opts := (validBallCovers G A v r).filter fun C => natEdgeWeight w C = ballOptWeight G w A v r
  have hne : opts.Nonempty := by
    have hmem := Finset.min'_mem ((validBallCovers G A v r).image (natEdgeWeight w))
      ⟨_, Finset.mem_image.mpr ⟨_, ballEdges_succ_mem_validBallCovers G A v r, rfl⟩⟩
    obtain ⟨C, hC, hCw⟩ := Finset.mem_image.mp hmem
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, hCw⟩⟩
  let m := (opts.image (edgeSetCode id)).min' (hne.image _)
  have hex : ∃ C ∈ opts, edgeSetCode id C = m := by
    obtain ⟨C, hC, hCm⟩ := Finset.mem_image.mp (Finset.min'_mem (opts.image (edgeSetCode id))
      (hne.image _))
    exact ⟨C, hC, hCm⟩
  Classical.choose hex

theorem ballOptCover_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (A : Finset (Sym2 V))
    (v : V) (r : ℕ) :
    ballOptCover G id w A v r ∈ validBallCovers G A v r ∧
    natEdgeWeight w (ballOptCover G id w A v r) = ballOptWeight G w A v r := by
  let opts := (validBallCovers G A v r).filter fun C => natEdgeWeight w C = ballOptWeight G w A v r
  have hne : opts.Nonempty := by
    have hmem := Finset.min'_mem ((validBallCovers G A v r).image (natEdgeWeight w))
      ⟨_, Finset.mem_image.mpr ⟨_, ballEdges_succ_mem_validBallCovers G A v r, rfl⟩⟩
    obtain ⟨C, hC, hCw⟩ := Finset.mem_image.mp hmem
    exact ⟨C, Finset.mem_filter.mpr ⟨hC, hCw⟩⟩
  have hex : ∃ C ∈ opts, edgeSetCode id C = (opts.image (edgeSetCode id)).min' (hne.image _) := by
    obtain ⟨C, hC, hCm⟩ := Finset.mem_image.mp (Finset.min'_mem (opts.image (edgeSetCode id))
      (hne.image _))
    exact ⟨C, hC, hCm⟩
  exact Finset.mem_filter.mp (Classical.choose_spec hex).1

theorem edgeSetCode_ballOptCover_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (A : Finset (Sym2 V))
    (v : V) (r : ℕ) {C : Finset (Sym2 V)}
    (hC : C ∈ validBallCovers G A v r) (hCw : natEdgeWeight w C = ballOptWeight G w A v r) :
    edgeSetCode id (ballOptCover G id w A v r) ≤ edgeSetCode id C := by
  let opts := (validBallCovers G A v r).filter fun D => natEdgeWeight w D = ballOptWeight G w A v r
  have hne : opts.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, hCw⟩⟩
  have hex : ∃ D ∈ opts, edgeSetCode id D = (opts.image (edgeSetCode id)).min' (hne.image _) := by
    obtain ⟨D, hD, hDm⟩ := Finset.mem_image.mp (Finset.min'_mem (opts.image (edgeSetCode id))
      (hne.image _))
    exact ⟨D, hD, hDm⟩
  change edgeSetCode id (Classical.choose hex) ≤ edgeSetCode id C
  rw [(Classical.choose_spec hex).2]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hCw⟩, rfl⟩)

theorem ballOptWeight_le_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℕ} {A : Finset (Sym2 V)}
    {v : V} {r : ℕ} {C : Finset (Sym2 V)} (hC : C ∈ validBallCovers G A v r) :
    ballOptWeight G w A v r ≤ natEdgeWeight w C :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨C, hC, rfl⟩)

/-- Carving radius chosen at vertex `v` in active edge set `A`. -/
@[expose] noncomputable def carveRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (A : Finset (Sym2 V)) (v : V) : ℕ :=
  if ballOptWeight G w A v 1 = 0 then 1
  else
    let _ := Classical.decPred (fun j : ℕ =>
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ))
    let good := (Finset.Icc 1 J).filter fun j =>
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ)
    if h : good.Nonempty then 2 * good.min' h + 1 else 2 * J + 1

/-- Single vertex carving step: updates `(A, S)` to `(A \ ballEdges G A v r, S ∪ C_v)`. -/
@[expose] noncomputable def carveAt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (state : Finset (Sym2 V) × Finset (Sym2 V)) (v : V) :
    Finset (Sym2 V) × Finset (Sym2 V) :=
  let A := state.1
  let S := state.2
  let r := carveRadius G w J ε A v
  let C := if ballOptWeight G w A v 1 = 0 then ∅ else ballOptCover G id w A v r
  (A \ ballEdges G A v r, S ∪ C)

/-- First component of `carveAt`: remaining active edge set. -/
theorem carveAt_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (state : Finset (Sym2 V) × Finset (Sym2 V)) (v : V) :
    (carveAt G id w J ε state v).1 =
      state.1 \ ballEdges G state.1 v (carveRadius G w J ε state.1 v) :=
  rfl

/-- Second component of `carveAt`: updated partial cover. -/
theorem carveAt_snd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (state : Finset (Sym2 V) × Finset (Sym2 V)) (v : V) :
    (carveAt G id w J ε state v).2 =
      state.2 ∪
        if ballOptWeight G w state.1 v 1 = 0 then ∅
        else ballOptCover G id w state.1 v (carveRadius G w J ε state.1 v) :=
  rfl

/-- Sequential ball carving along an arbitrary vertex list `L`. -/
@[expose] noncomputable def carveList {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (state : Finset (Sym2 V) × Finset (Sym2 V)) : List V → Finset (Sym2 V) × Finset (Sym2 V)
  | [] => state
  | v :: vs => carveList G id w J ε (carveAt G id w J ε state v) vs

/-- Base case of `carveList` on the empty list. -/
@[simp] theorem carveList_nil {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (state : Finset (Sym2 V) × Finset (Sym2 V)) :
    carveList G id w J ε state [] = state := rfl

/-- Step equation of `carveList` on a cons list. -/
theorem carveList_cons {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (state : Finset (Sym2 V) × Finset (Sym2 V)) (v : V) (vs : List V) :
    carveList G id w J ε state (v :: vs) =
      carveList G id w J ε (carveAt G id w J ε state v) vs := rfl

theorem carveRadius_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℕ) (J : ℕ) (ε : ℝ)
    (A : Finset (Sym2 V)) (v : V) :
    1 ≤ carveRadius G w J ε A v ∧ carveRadius G w J ε A v ≤ 2 * J + 1 := by
  unfold carveRadius
  split_ifs with h0
  · omega
  · dsimp only
    split_ifs with hne
    · have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      have hIcc := Finset.mem_Icc.mp hmem.1
      omega
    · omega

theorem carveRadius_eq_one_of_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℕ} {J : ℕ} {ε : ℝ}
    {A : Finset (Sym2 V)} {v : V} (h0 : ballOptWeight G w A v 1 = 0) :
    carveRadius G w J ε A v = 1 := by
  unfold carveRadius
  simp only [h0, ↓reduceIte]

theorem carveRadius_good_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : Sym2 V → ℕ} {J : ℕ} {ε : ℝ}
    {A : Finset (Sym2 V)} {v : V} (h0 : ballOptWeight G w A v 1 ≠ 0)
    (hex : ∃ j ∈ Finset.Icc 1 J,
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ)) :
    ∃ j ∈ Finset.Icc 1 J,
      carveRadius G w J ε A v = 2 * j + 1 ∧
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ) := by
  unfold carveRadius
  simp only [h0, ↓reduceIte]
  let _ : DecidablePred (fun j : ℕ =>
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ)) :=
    Classical.decPred _
  have hne : ((Finset.Icc 1 J).filter fun j =>
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ)).Nonempty := by
    obtain ⟨j, hjIcc, hj⟩ := hex
    exact ⟨j, Finset.mem_filter.mpr ⟨hjIcc, hj⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
  exact ⟨_, hmem.1, by simp only [hne, ↓reduceDIte], hmem.2⟩

theorem carveRadius_congr {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    {w₁ : Sym2 V₁ → ℕ} {w₂ : Sym2 V₂ → ℕ} {J : ℕ} {ε : ℝ}
    {A₁ : Finset (Sym2 V₁)} {A₂ : Finset (Sym2 V₂)} {v₁ : V₁} {v₂ : V₂}
    (h : ∀ r ≤ 2 * J + 1, ballOptWeight G₁ w₁ A₁ v₁ r = ballOptWeight G₂ w₂ A₂ v₂ r) :
    carveRadius G₁ w₁ J ε A₁ v₁ = carveRadius G₂ w₂ J ε A₂ v₂ := by
  unfold carveRadius
  rw [h 1 (by omega)]
  split_ifs with h0
  · rfl
  · let _ : DecidablePred (fun j : ℕ =>
        (ballOptWeight G₁ w₁ A₁ v₁ (2 * j + 1) : ℝ) ≤
          (1 + min ε 1) * (ballOptWeight G₁ w₁ A₁ v₁ (2 * j - 1) : ℝ)) :=
      Classical.decPred _
    let _ : DecidablePred (fun j : ℕ =>
        (ballOptWeight G₂ w₂ A₂ v₂ (2 * j + 1) : ℝ) ≤
          (1 + min ε 1) * (ballOptWeight G₂ w₂ A₂ v₂ (2 * j - 1) : ℝ)) :=
      Classical.decPred _
    have hfilt : ((Finset.Icc 1 J).filter fun j =>
        (ballOptWeight G₁ w₁ A₁ v₁ (2 * j + 1) : ℝ) ≤
          (1 + min ε 1) * (ballOptWeight G₁ w₁ A₁ v₁ (2 * j - 1) : ℝ)) =
      ((Finset.Icc 1 J).filter fun j =>
        (ballOptWeight G₂ w₂ A₂ v₂ (2 * j + 1) : ℝ) ≤
          (1 + min ε 1) * (ballOptWeight G₂ w₂ A₂ v₂ (2 * j - 1) : ℝ)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor <;> rintro ⟨⟨h1, h2⟩, hle⟩ <;> refine ⟨⟨h1, h2⟩, ?_⟩
      · rwa [← h (2 * j + 1) (by omega), ← h (2 * j - 1) (by omega)]
      · rwa [h (2 * j + 1) (by omega), h (2 * j - 1) (by omega)]
    simp only [hfilt]

/-- Existence of a small-growth index `j ∈ [1, carveJMax b W ε]` when `ballOptWeight G w A v 1 > 0`.
-/
private lemma exists_good_carve_index {V : Type*} [Fintype V] [DecidableEq V]
    {b W : ℕ} {ε : ℝ} (hε : 0 < ε)
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) {w : Sym2 V → ℕ}
    (hw_le : ∀ e ∈ G.edgeFinset, w e ≤ W) {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset)
    (v : V) (hpos : ballOptWeight G w A v 1 ≠ 0) :
    ∃ j ∈ Finset.Icc 1 (carveJMax b W ε),
      (ballOptWeight G w A v (2 * j + 1) : ℝ) ≤
        (1 + min ε 1) * (ballOptWeight G w A v (2 * j - 1) : ℝ) := by
  by_contra hno
  push Not at hno
  set ε' := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le : ε' ≤ 1 := min_le_right ε 1
  set J := carveJMax b W ε
  -- By induction on `k ≤ J`, `(1 + ε') ^ k ≤ ballOptWeight G w A v (2 * k + 1)`.
  have hgrow : ∀ k ≤ J, (1 + ε') ^ k ≤ (ballOptWeight G w A v (2 * k + 1) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero, mul_zero, zero_add]
      have h1 : 1 ≤ ballOptWeight G w A v 1 := Nat.pos_of_ne_zero hpos
      exact_mod_cast h1
    | succ k ih =>
      intro hk
      have hstep := hno (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub] at hstep
      have ih' := ih (by omega)
      calc (1 + ε') ^ (k + 1)
          = (1 + ε') * (1 + ε') ^ k := by ring
        _ ≤ (1 + ε') * (ballOptWeight G w A v (2 * k + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
        _ ≤ (ballOptWeight G w A v (2 * (k + 1) + 1) : ℝ) := le_of_lt hstep
  have hJ_gt : (1 + ε') ^ J < (ballOptWeight G w A v (2 * J + 1) : ℝ) := by
    have hM_pos : 1 ≤ Nat.ceil (1 / ε') := by
      have : (1 : ℝ) ≤ 1 / ε' := (one_le_div hε'_pos).mpr hε'_le
      exact_mod_cast this.trans (Nat.le_ceil _)
    have hJ_pos : 1 ≤ J := by
      dsimp only [J, carveJMax]
      have hM_ne : Nat.ceil (1 / min ε 1) ≠ 0 := Nat.pos_iff_ne_zero.mp hM_pos
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hM_ne (Nat.succ_ne_zero _))
    have hstep := hno J (Finset.mem_Icc.mpr ⟨hJ_pos, le_rfl⟩)
    have hprev := hgrow (J - 1) (by omega)
    have hsub1 : 2 * (J - 1) + 1 = 2 * J - 1 := by omega
    rw [hsub1] at hprev
    have hpow : (1 + ε') ^ J = (1 + ε') * (1 + ε') ^ (J - 1) := by
      conv_lhs => rw [show J = (J - 1) + 1 by omega]
      ring
    rw [hpow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hprev (by linarith)) hstep
  -- Upper bound on `ballOptWeight G w A v (2 * J + 1)` by total weight of `G.edgeFinset`.
  have hopt_le : ballOptWeight G w A v (2 * J + 1) ≤ natEdgeWeight w G.edgeFinset := by
    have h1 := ballOptWeight_le_of_mem (w := w)
      (ballEdges_succ_mem_validBallCovers G A v (2 * J + 1))
    have hsub : ballEdges G A v (2 * J + 1 + 1) ⊆ G.edgeFinset :=
      (ballEdges_subset G A v _).trans hA
    exact h1.trans (Finset.sum_le_sum_of_subset hsub)
  have hcardV : Fintype.card V ≤ 2 ^ b := by
    let f : V → Fin (2 ^ b) := fun x => ⟨id x, hid_lt x⟩
    have hf : Function.Injective f := fun x y h => hid (congrArg Fin.val h)
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hcardE : G.edgeFinset.card ≤ 2 ^ (2 * b) := by
    have hsym : Fintype.card (Sym2 V) ≤ (Fintype.card V) ^ 2 := by
      rw [Sym2.card, Nat.choose_two_right]
      have hn : (Fintype.card V + 1) * Fintype.card V / 2 ≤ Fintype.card V * Fintype.card V := by
        cases hV : Fintype.card V with
        | zero => simp
        | succ m =>
          exact Nat.div_le_of_le_mul (by nlinarith)
      simpa [sq] using hn
    calc G.edgeFinset.card ≤ Fintype.card (Sym2 V) := Finset.card_le_univ _
      _ ≤ (Fintype.card V) ^ 2 := hsym
      _ ≤ (2 ^ b) ^ 2 := Nat.pow_le_pow_left hcardV 2
      _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
  have htot : natEdgeWeight w G.edgeFinset ≤ 2 ^ (2 * b + Nat.clog 2 (W + 1) + 1) := by
    have hW_lt : W ≤ 2 ^ Nat.clog 2 (W + 1) :=
      (Nat.le_succ W).trans (Nat.le_pow_clog (by omega) (W + 1))
    calc natEdgeWeight w G.edgeFinset
        ≤ ∑ _e ∈ G.edgeFinset, W := Finset.sum_le_sum fun e he => hw_le e he
      _ = G.edgeFinset.card * W := by simp
      _ ≤ 2 ^ (2 * b) * 2 ^ Nat.clog 2 (W + 1) := Nat.mul_le_mul hcardE hW_lt
      _ = 2 ^ (2 * b + Nat.clog 2 (W + 1)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * b + Nat.clog 2 (W + 1) + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  -- Lower bound `(1 + ε') ^ J ≥ 2 ^ (2 * b + Nat.clog 2 (W + 1) + 1)` via Bernoulli.
  have hbern : (2 : ℝ) ≤ (1 + ε') ^ Nat.ceil (1 / ε') := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ ε' by linarith) (Nat.ceil (1 / ε'))
    have h2 : (1 : ℝ) ≤ (Nat.ceil (1 / ε') : ℝ) * ε' :=
      (div_le_iff₀ hε'_pos).mp (Nat.le_ceil (1 / ε'))
    linarith
  have hpow_ge : ((2 ^ (2 * b + Nat.clog 2 (W + 1) + 1) : ℕ) : ℝ) ≤ (1 + ε') ^ J := by
    dsimp only [J, carveJMax]
    rw [pow_mul]
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hbern (2 * b + Nat.clog 2 (W + 1) + 1)
    have h2 : ((2 ^ (2 * b + Nat.clog 2 (W + 1) + 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ (2 * b + Nat.clog 2 (W + 1) + 1) := by norm_num
    rw [h2]
    exact h1
  have hopt_real : (ballOptWeight G w A v (2 * J + 1) : ℝ) ≤
      ((2 ^ (2 * b + Nat.clog 2 (W + 1) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hopt_le.trans htot
  linarith

/-- Soundness and approximation ratio of sequential ball carving along any complete vertex list
`L` (`∀ v, v ∈ L`). -/
theorem carveList_correct {V : Type*} [Fintype V] [DecidableEq V]
    {b W : ℕ} {ε : ℝ} (hε : 0 < ε)
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id)
    (hid_lt : ∀ v, id v < 2 ^ b) {w : Sym2 V → ℕ}
    (hw_pos : ∀ e ∈ G.edgeFinset, 1 ≤ w e) (hw_le : ∀ e ∈ G.edgeFinset, w e ≤ W)
    {L : List V} (hL : ∀ v : V, v ∈ L) :
    let res := carveList G id w (carveJMax b W ε) ε (G.edgeFinset, ∅) L
    IsTriangleEdgeTransversal G res.2 ∧
    ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
      (natEdgeWeight w res.2 : ℝ) ≤ (1 + ε) * (natEdgeWeight w OPT : ℝ) := by
  set J := carveJMax b W ε
  set ε' := min ε 1
  -- Inductive invariant along any list `xs` starting from `(A, S)` with `A ⊆ G.edgeFinset` and
  -- `S ⊆ G.edgeFinset`.
  have hinv : ∀ (xs : List V) (A S : Finset (Sym2 V)),
      A ⊆ G.edgeFinset → S ⊆ G.edgeFinset →
      let res := carveList G id w J ε (A, S) xs
      res.1 ⊆ A ∧
      res.2 ⊆ G.edgeFinset ∧
      S ⊆ res.2 ∧
      (∀ v ∈ xs, ∀ e ∈ ballEdges G A v 1, e ∉ res.1) ∧
      (∀ t ∈ G.cliqueFinset 3,
        (∀ u ∈ t, ∀ x ∈ t, u ≠ x → s(u, x) ∈ A) →
        (∃ u ∈ t, ∃ x ∈ t, u ≠ x ∧ s(u, x) ∉ res.1) →
        ∃ e ∈ res.2, EdgeCoversTriangle e t) ∧
      (∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
        (natEdgeWeight w res.2 : ℝ) ≤
          (natEdgeWeight w S : ℝ) + (1 + ε') * (natEdgeWeight w (OPT ∩ (A \ res.1)) : ℝ)) := by
    intro xs
    induction xs with
    | nil =>
      intro A S hA hS
      refine ⟨Finset.Subset.rfl, hS, Finset.Subset.rfl, (fun _ h => by cases h), ?_, ?_⟩
      · intro t _ hall ⟨u, hu, x, hx, hux, hnot⟩
        exact (hnot (hall u hu x hx hux)).elim
      · intro OPT _
        simp [carveList, natEdgeWeight]
    | cons v vs ih =>
      intro A S hA hS
      dsimp only [carveList]
      set r := carveRadius G w J ε A v
      set B := ballEdges G A v r
      set C := if ballOptWeight G w A v 1 = 0 then ∅ else ballOptCover G id w A v r
      have hr := carveRadius_bounds G w J ε A v
      have hA1 : A \ B ⊆ G.edgeFinset := Finset.sdiff_subset.trans hA
      have hC_sub_A : C ⊆ A := by
        dsimp only [C]
        split_ifs with h0
        · exact Finset.empty_subset _
        · have hmem := (ballOptCover_spec G id w A v r).1
          rw [mem_validBallCovers_iff] at hmem
          exact hmem.1.trans (ballEdges_subset _ _ _ _)
      have hS1 : S ∪ C ⊆ G.edgeFinset := Finset.union_subset hS (hC_sub_A.trans hA)
      obtain ⟨hA_sub, hS_sub, hS_mono, hdel_vs, hcov_vs, hwt_vs⟩ := ih (A \ B) (S ∪ C) hA1 hS1
      set res := carveList G id w J ε (A \ B, S ∪ C) vs
      -- Every triangle in `ballTriangles G A v r` is covered by `C`.
      have hC_cov : ∀ t ∈ ballTriangles G A v r, ∃ e ∈ C, EdgeCoversTriangle e t := by
        intro t ht
        dsimp only [C]
        split_ifs with h0
        · have hr1 : r = 1 := carveRadius_eq_one_of_zero h0
          have hspec := ballOptCover_spec G id w A v 1
          have hwt0 : natEdgeWeight w (ballOptCover G id w A v 1) = 0 := hspec.2.trans h0
          have hempty : ballOptCover G id w A v 1 = ∅ := by
            by_contra hne
            obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            have heG : e ∈ G.edgeFinset := by
              have hmem := hspec.1
              rw [mem_validBallCovers_iff] at hmem
              exact hA (ballEdges_subset _ _ _ _ (hmem.1 he))
            have hge : 1 ≤ natEdgeWeight w (ballOptCover G id w A v 1) :=
              (hw_pos e heG).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) he)
            omega
          have hmem := hspec.1
          rw [mem_validBallCovers_iff] at hmem
          rw [hr1] at ht
          obtain ⟨e, heC, _⟩ := hmem.2 t ht
          rw [hempty] at heC; exact (Finset.notMem_empty _ heC).elim
        · have hmem := (ballOptCover_spec G id w A v r).1
          rw [mem_validBallCovers_iff] at hmem
          exact hmem.2 t ht
      -- Weight bound for the single step at `v`: `w(C) ≤ (1 + ε') * w(OPT ∩ B)`.
      have hC_wt : ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
          (natEdgeWeight w C : ℝ) ≤ (1 + ε') * (natEdgeWeight w (OPT ∩ B) : ℝ) := by
        intro OPT hOPT
        dsimp only [C]
        split_ifs with h0
        · simp only [natEdgeWeight, Finset.sum_empty, Nat.cast_zero]
          exact mul_nonneg (by linarith [min_le_right ε 1, lt_min hε zero_lt_one])
            (Nat.cast_nonneg _)
        · have hex := exists_good_carve_index hε hid hid_lt hw_le hA v h0
          obtain ⟨j, hjIcc, hr_eq, hj_le⟩ := carveRadius_good_spec h0 hex
          have hr_eq' : r = 2 * j + 1 := hr_eq
          have hj_Icc := Finset.mem_Icc.mp hjIcc
          have hC_eq : natEdgeWeight w (ballOptCover G id w A v r) = ballOptWeight G w A v r :=
            (ballOptCover_spec G id w A v r).2
          rw [hC_eq, hr_eq']
          -- `D' := OPT ∩ ballEdges G A v (2 * j)` covers `ballTriangles G A v (2 * j - 1)` and
          -- is a subset of `OPT ∩ B`.
          let D' := OPT ∩ ballEdges G A v (2 * j)
          have hOPT' := isTriangleEdgeTransversal_iff_finset.mp hOPT
          have hD'_valid : D' ∈ validBallCovers G A v (2 * j - 1) := by
            rw [mem_validBallCovers_iff]
            have h2j : 2 * j - 1 + 1 = 2 * j := by omega
            rw [h2j]
            refine ⟨Finset.inter_subset_right, fun t ht => ?_⟩
            have ht' := ht
            rw [mem_ballTriangles_iff] at ht'
            obtain ⟨e, heOPT, hecov⟩ := hOPT'.2 t ht'.1
            refine ⟨e, Finset.mem_inter.mpr ⟨heOPT, ?_⟩, hecov⟩
            rw [mem_ballEdges_iff]
            induction e using Sym2.ind with
            | _ a c =>
              have hac_ne : a ≠ c := G.ne_of_adj (G.mem_edgeFinset.mp (hOPT'.1 heOPT))
              have ⟨ha, hc⟩ := edgeCoversTriangle_mk_iff.mp hecov
              refine ⟨ht'.2.1 a ha c hc hac_ne, fun x hx => ?_⟩
              have hxt : x ∈ t := hecov x hx
              have hd := mem_ball_succ_of_mem_ballTriangles ht hxt
              rwa [h2j] at hd
          have hD'_le : ballOptWeight G w A v (2 * j - 1) ≤ natEdgeWeight w (OPT ∩ B) := by
            have h1 := ballOptWeight_le_of_mem (w := w) hD'_valid
            have hsub : D' ⊆ OPT ∩ B := Finset.inter_subset_inter_left fun e he => by
              dsimp only [B]; rw [hr_eq']
              rw [mem_ballEdges_iff] at he ⊢
              exact ⟨he.1, fun x hx => (he.2 x hx).trans (by exact_mod_cast Nat.le_succ (2 * j))⟩
            exact h1.trans (Finset.sum_le_sum_of_subset hsub)
          calc (ballOptWeight G w A v (2 * j + 1) : ℝ)
              ≤ (1 + ε') * (ballOptWeight G w A v (2 * j - 1) : ℝ) := hj_le
            _ ≤ (1 + ε') * (natEdgeWeight w (OPT ∩ B) : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hD'_le)
                (by linarith [lt_min hε zero_lt_one])
      refine ⟨hA_sub.trans Finset.sdiff_subset, hS_sub, Finset.subset_union_left.trans hS_mono,
        ?_, ?_, ?_⟩
      · intro w' hw' e he
        rcases List.mem_cons.mp hw' with rfl | hvs
        · intro hmem
          have h1 := hA_sub hmem
          rw [Finset.mem_sdiff] at h1
          apply h1.2
          rw [mem_ballEdges_iff] at he ⊢
          exact ⟨he.1, fun x hx => (he.2 x hx).trans (Nat.cast_le.mpr hr.1)⟩
        · by_cases heB : e ∈ B
          · intro hmem
            exact (Finset.mem_sdiff.mp (hA_sub hmem)).2 heB
          · apply hdel_vs w' hvs e
            rw [mem_ballEdges_iff] at he ⊢
            exact ⟨Finset.mem_sdiff.mpr ⟨he.1, heB⟩, he.2⟩
      · intro t ht hall hlost
        by_cases hhit : ∃ u ∈ t, ∃ x ∈ t, u ≠ x ∧ s(u, x) ∈ B
        · obtain ⟨u, hu, x, hx, hux, hB⟩ := hhit
          have htB : t ∈ ballTriangles G A v r := by
            rw [mem_ballTriangles_iff]
            exact ⟨ht, hall, s(u, x), hB, edgeCoversTriangle_mk_iff.mpr ⟨hu, hx⟩⟩
          obtain ⟨e, heC, hecov⟩ := hC_cov t htB
          exact ⟨e, hS_mono (Finset.mem_union_right _ heC), hecov⟩
        · push Not at hhit
          exact hcov_vs t ht (fun u hu x hx hux =>
            Finset.mem_sdiff.mpr ⟨hall u hu x hx hux, hhit u hu x hx hux⟩) hlost
      · intro OPT hOPT
        have hwt1 := hwt_vs OPT hOPT
        have hS_union : natEdgeWeight w (S ∪ C) ≤ natEdgeWeight w S + natEdgeWeight w C := by
          unfold natEdgeWeight
          have := Finset.sum_union_inter (s₁ := S) (s₂ := C) (f := w)
          omega
        have hdisj : Disjoint (OPT ∩ B) (OPT ∩ ((A \ B) \ res.1)) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          rw [Finset.mem_inter] at he1 he2
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at he2
          exact he2.2.1.2 he1.2
        have hunion : (OPT ∩ B) ∪ (OPT ∩ ((A \ B) \ res.1)) = OPT ∩ (A \ res.1) := by
          ext e
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, ⟨h2, _⟩, h3⟩)
            · refine ⟨h1, ballEdges_subset _ _ _ _ h2, fun hmem =>
                (Finset.mem_sdiff.mp (hA_sub hmem)).2 h2⟩
            · exact ⟨h1, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩
            by_cases hB : e ∈ B
            · exact Or.inl ⟨h1, hB⟩
            · exact Or.inr ⟨h1, ⟨h2, hB⟩, h3⟩
        have hwt_add : natEdgeWeight w (OPT ∩ B) + natEdgeWeight w (OPT ∩ ((A \ B) \ res.1)) =
            natEdgeWeight w (OPT ∩ (A \ res.1)) := by
          unfold natEdgeWeight
          rw [← Finset.sum_union hdisj, hunion]
        have hC' := hC_wt OPT hOPT
        have hS_union_r : (natEdgeWeight w (S ∪ C) : ℝ) ≤
            (natEdgeWeight w S : ℝ) + (natEdgeWeight w C : ℝ) := by exact_mod_cast hS_union
        have hwt_add_r : (natEdgeWeight w (OPT ∩ B) : ℝ) +
            (natEdgeWeight w (OPT ∩ ((A \ B) \ res.1)) : ℝ) =
            (natEdgeWeight w (OPT ∩ (A \ res.1)) : ℝ) := by exact_mod_cast hwt_add
        have hdist : (1 + ε') * (natEdgeWeight w (OPT ∩ B) : ℝ) +
            (1 + ε') * (natEdgeWeight w (OPT ∩ ((A \ B) \ res.1)) : ℝ) =
            (1 + ε') * (natEdgeWeight w (OPT ∩ (A \ res.1)) : ℝ) := by
          rw [← mul_add, hwt_add_r]
        have hwt1' : (natEdgeWeight w res.2 : ℝ) ≤
            (natEdgeWeight w (S ∪ C) : ℝ) +
              (1 + ε') * (natEdgeWeight w (OPT ∩ ((A \ B) \ res.1)) : ℝ) := hwt1
        change (natEdgeWeight w res.2 : ℝ) ≤
          (natEdgeWeight w S : ℝ) + (1 + ε') * (natEdgeWeight w (OPT ∩ (A \ res.1)) : ℝ)
        linarith
  obtain ⟨hA_sub, hS_sub, _, hdel, hcov, hwt⟩ :=
    hinv L G.edgeFinset ∅ Finset.Subset.rfl (Finset.empty_subset _)
  set res := carveList G id w J ε (G.edgeFinset, ∅) L
  have hA_empty : res.1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have heG : e ∈ G.edgeFinset := hA_sub he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp heG
      have hmem : s(u, v) ∈ ballEdges G G.edgeFinset u 1 := by
        rw [mem_ballEdges_iff]
        refine ⟨heG, fun x hx => ?_⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · simp
        · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huv)
      exact hdel u (hL u) s(u, v) hmem he
  refine ⟨?_, ?_⟩
  · rw [isTriangleEdgeTransversal_iff_finset]
    refine ⟨hS_sub, fun t ht => ?_⟩
    have hcl := SimpleGraph.mem_cliqueFinset_iff.mp ht
    have h1lt : 1 < t.card := by have := hcl.2; omega
    obtain ⟨u, hu, x, hx, hux⟩ := Finset.one_lt_card.mp h1lt
    exact hcov t ht (fun a ha c hc hac => G.mem_edgeFinset.mpr (hcl.1 ha hc hac))
      ⟨u, hu, x, hx, hux, by rw [hA_empty]; exact Finset.notMem_empty _⟩
  · intro OPT hOPT
    have h1 := hwt OPT hOPT
    have hsub : OPT ∩ (G.edgeFinset \ res.1) ⊆ OPT := Finset.inter_subset_left
    have hle : natEdgeWeight w (OPT ∩ (G.edgeFinset \ res.1)) ≤ natEdgeWeight w OPT :=
      Finset.sum_le_sum_of_subset hsub
    have hle_r : (natEdgeWeight w (OPT ∩ (G.edgeFinset \ res.1)) : ℝ) ≤
        (natEdgeWeight w OPT : ℝ) := by exact_mod_cast hle
    have hε'_le : ε' ≤ ε := min_le_left ε 1
    simp only [natEdgeWeight, Finset.sum_empty, Nat.cast_zero, zero_add] at h1
    calc (natEdgeWeight w res.2 : ℝ)
        ≤ (1 + ε') * (natEdgeWeight w (OPT ∩ (G.edgeFinset \ res.1)) : ℝ) := h1
      _ ≤ (1 + ε') * (natEdgeWeight w OPT : ℝ) :=
        mul_le_mul_of_nonneg_left hle_r (by linarith [lt_min hε zero_lt_one])
      _ ≤ (1 + ε) * (natEdgeWeight w OPT : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end BallCarving

section BallCarvingLocality

/-- Edge neighborhood predicate for a vertex set `K`: `e` has at least one endpoint within distance
`R + 1` of some vertex in `K`. -/
@[expose] def NearCluster {V : Type*} (G : SimpleGraph V) (R : ℕ) (K : Set V) (e : Sym2 V) : Prop :=
  ∃ v ∈ K, ∃ x ∈ e, G.edist v x ≤ ((R + 1 : ℕ) : ℕ∞)

/-- Two active edge sets agreeing on `B_G(v, R + 1)` produce identical `carveAt` decisions at `v`.
-/
theorem carveAt_congr_ball {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} {w : Sym2 V → ℕ} {J : ℕ} {ε : ℝ}
    {A₁ A₂ : Finset (Sym2 V)} {v : V}
    (hagree : ∀ e, (∀ x ∈ e, G.edist v x ≤ ((2 * J + 2 : ℕ) : ℕ∞)) → (e ∈ A₁ ↔ e ∈ A₂)) :
    carveRadius G w J ε A₁ v = carveRadius G w J ε A₂ v ∧
    ballEdges G A₁ v (carveRadius G w J ε A₁ v) = ballEdges G A₂ v (carveRadius G w J ε A₂ v) ∧
    (if ballOptWeight G w A₁ v 1 = 0 then (∅ : Finset (Sym2 V))
      else ballOptCover G id w A₁ v (carveRadius G w J ε A₁ v)) =
    (if ballOptWeight G w A₂ v 1 = 0 then (∅ : Finset (Sym2 V))
      else ballOptCover G id w A₂ v (carveRadius G w J ε A₂ v)) := by
  have hbe : ∀ r ≤ 2 * J + 2, ballEdges G A₁ v r = ballEdges G A₂ v r := by
    intro r hr
    ext e
    simp only [mem_ballEdges_iff]
    constructor <;> rintro ⟨he, hd⟩
    · exact ⟨(hagree e fun x hx => (hd x hx).trans (Nat.cast_le.mpr hr)).mp he, hd⟩
    · exact ⟨(hagree e fun x hx => (hd x hx).trans (Nat.cast_le.mpr hr)).mpr he, hd⟩
  have hbt : ∀ r ≤ 2 * J + 1, ballTriangles G A₁ v r = ballTriangles G A₂ v r := by
    intro r hr
    ext t
    simp only [mem_ballTriangles_iff]
    constructor <;> rintro ⟨ht, hall, e, heB, hecov⟩
    · have ht1 : t ∈ ballTriangles G A₁ v r :=
        mem_ballTriangles_iff.mpr ⟨ht, hall, e, heB, hecov⟩
      refine ⟨ht, fun u hu x hx hux => ?_, e, hbe r (by omega) ▸ heB, hecov⟩
      have hd : ∀ y ∈ s(u, x), G.edist v y ≤ ((2 * J + 2 : ℕ) : ℕ∞) := fun y hy => by
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact (mem_ball_succ_of_mem_ballTriangles ht1 hu).trans (Nat.cast_le.mpr (by omega))
        · exact (mem_ball_succ_of_mem_ballTriangles ht1 hx).trans (Nat.cast_le.mpr (by omega))
      exact (hagree _ hd).mp (hall u hu x hx hux)
    · have ht2 : t ∈ ballTriangles G A₂ v r :=
        mem_ballTriangles_iff.mpr ⟨ht, hall, e, heB, hecov⟩
      refine ⟨ht, fun u hu x hx hux => ?_, e, (hbe r (by omega)).symm ▸ heB, hecov⟩
      have hd : ∀ y ∈ s(u, x), G.edist v y ≤ ((2 * J + 2 : ℕ) : ℕ∞) := fun y hy => by
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact (mem_ball_succ_of_mem_ballTriangles ht2 hu).trans (Nat.cast_le.mpr (by omega))
        · exact (mem_ball_succ_of_mem_ballTriangles ht2 hx).trans (Nat.cast_le.mpr (by omega))
      exact (hagree _ hd).mpr (hall u hu x hx hux)
  have hvc : ∀ r ≤ 2 * J + 1, validBallCovers G A₁ v r = validBallCovers G A₂ v r := by
    intro r hr
    ext C
    simp only [mem_validBallCovers_iff, hbe (r + 1) (by omega), hbt r hr]
  have hbw : ∀ r ≤ 2 * J + 1, ballOptWeight G w A₁ v r = ballOptWeight G w A₂ v r := by
    intro r hr
    unfold ballOptWeight
    congr 1; congr 1
    exact hvc r hr
  have hbc : ∀ r ≤ 2 * J + 1, ballOptCover G id w A₁ v r = ballOptCover G id w A₂ v r := by
    intro r hr
    unfold ballOptCover
    have h1 := hvc r hr
    have h2 := hbw r hr
    simp only [h1, h2]
  have hrad : carveRadius G w J ε A₁ v = carveRadius G w J ε A₂ v :=
    carveRadius_congr hbw
  have hr_le : carveRadius G w J ε A₁ v ≤ 2 * J + 1 := (carveRadius_bounds G w J ε A₁ v).2
  refine ⟨hrad, ?_, ?_⟩
  · rw [← hrad]; exact hbe _ (by omega)
  · rw [hbw 1 (by omega), ← hrad]
    split_ifs with h0
    · rfl
    · exact hbc _ hr_le

/-- Cluster isolation along any vertex list `L`: if every vertex of `L` outside `K` lies at distance
`> 2 * (2 * J + 1) + 3` from every vertex of `K`, then running `carveList` on `L` agrees with
running `carveList` on `L.filter (· ∈ K)` on every edge `e` satisfying `NearCluster G (2*J+1) K e`.
-/
theorem carveList_filter_cluster {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} {w : Sym2 V → ℕ} {J : ℕ} {ε : ℝ}
    {K : Set V} [DecidablePred (· ∈ K)]
    {L : List V}
    (hfar : ∀ x ∈ L, x ∉ K → ∀ v ∈ K, ((2 * (2 * J + 1) + 3 : ℕ) : ℕ∞) < G.edist v x)
    {A₁ A₂ S₁ S₂ : Finset (Sym2 V)}
    (hA : ∀ e, NearCluster G (2 * J + 1) K e → (e ∈ A₁ ↔ e ∈ A₂))
    (hS : ∀ e, NearCluster G (2 * J + 1) K e → (e ∈ S₁ ↔ e ∈ S₂)) :
    let r₁ := carveList G id w J ε (A₁, S₁) L
    let r₂ := carveList G id w J ε (A₂, S₂) (L.filter fun x => decide (x ∈ K))
    (∀ e, NearCluster G (2 * J + 1) K e → (e ∈ r₁.1 ↔ e ∈ r₂.1)) ∧
    (∀ e, NearCluster G (2 * J + 1) K e → (e ∈ r₁.2 ↔ e ∈ r₂.2)) := by
  induction L generalizing A₁ A₂ S₁ S₂ with
  | nil => exact ⟨hA, hS⟩
  | cons x xs ih =>
    have hfar_xs : ∀ y ∈ xs, y ∉ K → ∀ v ∈ K, ((2 * (2 * J + 1) + 3 : ℕ) : ℕ∞) < G.edist v y :=
      fun y hy => hfar y (List.mem_cons_of_mem _ hy)
    by_cases hxK : x ∈ K
    · simp only [List.filter_cons, decide_eq_true hxK, ↓reduceIte, carveList]
      have hball : ∀ e, (∀ y ∈ e, G.edist x y ≤ ((2 * J + 2 : ℕ) : ℕ∞)) → (e ∈ A₁ ↔ e ∈ A₂) := by
        intro e he
        induction e using Sym2.ind with
        | _ a c => exact hA s(a, c) ⟨x, hxK, a, by simp, he a (by simp)⟩
      obtain ⟨_, hbe, hC⟩ := carveAt_congr_ball (G := G) (id := id) (w := w) (J := J) (ε := ε)
        hball
      apply ih hfar_xs
      · intro e he
        change e ∈ A₁ \ _ ↔ e ∈ A₂ \ _
        simp only [Finset.mem_sdiff, hbe]
        exact and_congr (hA e he) Iff.rfl
      · intro e he
        change e ∈ S₁ ∪ _ ↔ e ∈ S₂ ∪ _
        simp only [Finset.mem_union, hC]
        exact or_congr (hS e he) Iff.rfl
    · simp only [List.filter_cons, decide_eq_false hxK, Bool.false_eq_true, ↓reduceIte, carveList]
      have hx_far : ∀ v ∈ K, ((2 * (2 * J + 1) + 3 : ℕ) : ℕ∞) < G.edist v x :=
        hfar x (List.mem_cons_self) hxK
      have hnot_near : ∀ e, (∀ y ∈ e, G.edist x y ≤ ((2 * J + 2 : ℕ) : ℕ∞)) →
          ¬ NearCluster G (2 * J + 1) K e := by
        intro e he ⟨v, hvK, y, hye, hvy⟩
        have hxy : G.edist x y ≤ ((2 * J + 2 : ℕ) : ℕ∞) := he y hye
        have htri : G.edist v x ≤ ((2 * (2 * J + 1) + 2 : ℕ) : ℕ∞) := by
          calc G.edist v x ≤ G.edist v y + G.edist y x := G.edist_triangle
            _ = G.edist v y + G.edist x y := by rw [SimpleGraph.edist_comm (u := y)]
            _ ≤ ((2 * J + 1 + 1 : ℕ) : ℕ∞) + ((2 * J + 2 : ℕ) : ℕ∞) := add_le_add hvy hxy
            _ = ((2 * (2 * J + 1) + 2 : ℕ) : ℕ∞) := by push_cast; ring
        have hlt := hx_far v hvK
        have hle : ((2 * (2 * J + 1) + 2 : ℕ) : ℕ∞) ≤ ((2 * (2 * J + 1) + 3 : ℕ) : ℕ∞) := by
          exact_mod_cast Nat.le_succ _
        exact not_lt_of_ge (htri.trans hle) hlt
      apply ih hfar_xs
      · intro e he
        change e ∈ A₁ \ _ ↔ e ∈ A₂
        simp only [Finset.mem_sdiff]
        have hnotB : e ∉ ballEdges G A₁ x (carveRadius G w J ε A₁ x) := by
          intro hmem
          rw [mem_ballEdges_iff] at hmem
          have hr := (carveRadius_bounds G w J ε A₁ x).2
          exact hnot_near e (fun y hy => (hmem.2 y hy).trans (Nat.cast_le.mpr (by omega))) he
        simp only [hnotB, not_false_eq_true, and_true]
        exact hA e he
      · intro e he
        change e ∈ S₁ ∪ _ ↔ e ∈ S₂
        simp only [Finset.mem_union]
        have hnotC : e ∉ (if ballOptWeight G w A₁ x 1 = 0 then ∅
            else ballOptCover G id w A₁ x (carveRadius G w J ε A₁ x)) := by
          split_ifs with h0
          · exact Finset.notMem_empty _
          · intro hmem
            have hvc := (ballOptCover_spec G id w A₁ x (carveRadius G w J ε A₁ x)).1
            rw [mem_validBallCovers_iff] at hvc
            have hbe := mem_ballEdges_iff.mp (hvc.1 hmem)
            have hr := (carveRadius_bounds G w J ε A₁ x).2
            exact hnot_near e (fun y hy => (hbe.2 y hy).trans (Nat.cast_le.mpr (by omega))) he
        simp only [hnotC, or_false]
        exact hS e he

/-- Transport of a single `carveAt` step across a `BallIso` covering `B_G(v, 2 * J + 2)`. -/
theorem carveAt_ballIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {Input : Type}
    {R J : ℕ} (hR : 2 * J + 2 ≤ R) {ε : ℝ}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (hid₁ : Function.Injective id₁) (hid₂ : Function.Injective id₂)
    {w₁ : Sym2 V₁ → ℕ} {w₂ : Sym2 V₂ → ℕ}
    (e : BallIso R G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    (hw : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}),
      G₁.Adj x.1 y.1 → w₁ s(x.1, y.1) = w₂ s((e.toEquiv x).1, (e.toEquiv y).1))
    {A₁ : Finset (Sym2 V₁)} {A₂ : Finset (Sym2 V₂)}
    (hA₁_sub : A₁ ⊆ G₁.edgeFinset) (_hA₂_sub : A₂ ⊆ G₂.edgeFinset)
    (hA : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}),
      s(x.1, y.1) ∈ A₁ ↔ s((e.toEquiv x).1, (e.toEquiv y).1) ∈ A₂) :
    carveRadius G₁ w₁ J ε A₁ u₁ = carveRadius G₂ w₂ J ε A₂ u₂ ∧
    (∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}),
      s(x.1, y.1) ∈ ballEdges G₁ A₁ u₁ (carveRadius G₁ w₁ J ε A₁ u₁) ↔
        s((e.toEquiv x).1, (e.toEquiv y).1) ∈
          ballEdges G₂ A₂ u₂ (carveRadius G₂ w₂ J ε A₂ u₂)) ∧
    (∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}),
      s(x.1, y.1) ∈ (if ballOptWeight G₁ w₁ A₁ u₁ 1 = 0 then ∅
          else ballOptCover G₁ id₁ w₁ A₁ u₁ (carveRadius G₁ w₁ J ε A₁ u₁)) ↔
        s((e.toEquiv x).1, (e.toEquiv y).1) ∈ (if ballOptWeight G₂ w₂ A₂ u₂ 1 = 0 then ∅
          else ballOptCover G₂ id₂ w₂ A₂ u₂ (carveRadius G₂ w₂ J ε A₂ u₂))) := by
  -- Map an edge subset `C ⊆ ballEdges G₁ A₁ u₁ r` (`r ≤ R`) to `Finset (Sym2 V₂)` via `e`.
  let mapEdge (f : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)} → V₂) (a : Sym2 V₁) : Sym2 V₂ :=
    Sym2.lift ⟨fun x y =>
      let _ := Classical.propDecidable (G₁.edist u₁ x ≤ (R : ℕ∞) ∧ G₁.edist u₁ y ≤ (R : ℕ∞))
      if h : G₁.edist u₁ x ≤ (R : ℕ∞) ∧ G₁.edist u₁ y ≤ (R : ℕ∞) then
        s(f ⟨x, h.1⟩, f ⟨y, h.2⟩)
      else s(u₂, u₂), fun x y => by
        dsimp only
        by_cases h1 : G₁.edist u₁ x ≤ (R : ℕ∞) ∧ G₁.edist u₁ y ≤ (R : ℕ∞)
        · have h2 : G₁.edist u₁ y ≤ (R : ℕ∞) ∧ G₁.edist u₁ x ≤ (R : ℕ∞) := ⟨h1.2, h1.1⟩
          rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          exact Sym2.eq_swap
        · have h2 : ¬ (G₁.edist u₁ y ≤ (R : ℕ∞) ∧ G₁.edist u₁ x ≤ (R : ℕ∞)) :=
            fun h => h1 ⟨h.2, h.1⟩
          rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]⟩ a
  let fwd : Sym2 V₁ → Sym2 V₂ := mapEdge (fun x => (e.toEquiv x).1)
  have hfwd_mk : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}),
      fwd s(x.1, y.1) = s((e.toEquiv x).1, (e.toEquiv y).1) := fun x y => by
    simp [fwd, mapEdge, x.2, y.2]
  have hfwd_key : ∀ a ∈ ballEdges G₁ A₁ u₁ R, edgeKey id₂ (fwd a) = edgeKey id₁ a := by
    intro a ha
    rw [mem_ballEdges_iff] at ha
    induction a using Sym2.ind with
    | _ x y =>
      have hx : G₁.edist u₁ x ≤ (R : ℕ∞) := ha.2 x (by simp)
      have hy : G₁.edist u₁ y ≤ (R : ℕ∞) := ha.2 y (by simp)
      rw [hfwd_mk ⟨x, hx⟩ ⟨y, hy⟩]
      simp only [edgeKey, Sym2.lift_mk, ← e.map_id ⟨x, hx⟩, ← e.map_id ⟨y, hy⟩]
  have hfwd_wt : ∀ a ∈ ballEdges G₁ A₁ u₁ R, w₂ (fwd a) = w₁ a := by
    intro a ha
    rw [mem_ballEdges_iff] at ha
    induction a using Sym2.ind with
    | _ x y =>
      have hx : G₁.edist u₁ x ≤ (R : ℕ∞) := ha.2 x (by simp)
      have hy : G₁.edist u₁ y ≤ (R : ℕ∞) := ha.2 y (by simp)
      rw [hfwd_mk ⟨x, hx⟩ ⟨y, hy⟩]
      exact (hw ⟨x, hx⟩ ⟨y, hy⟩ (G₁.mem_edgeFinset.mp (hA₁_sub ha.1))).symm
  have hfwd_injOn : Set.InjOn fwd (ballEdges G₁ A₁ u₁ R : Set (Sym2 V₁)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    apply edgeKey_injective hid₁
    rw [← hfwd_key a₁ ha₁, ← hfwd_key a₂ ha₂, heq]
  have hbe_img : ∀ r ≤ R, (ballEdges G₁ A₁ u₁ r).image fwd = ballEdges G₂ A₂ u₂ r := by
    intro r hr
    ext a₂
    simp only [Finset.mem_image, mem_ballEdges_iff]
    constructor
    · rintro ⟨a₁, ⟨ha₁A, ha₁d⟩, rfl⟩
      induction a₁ using Sym2.ind with
      | _ x y =>
        have hx : G₁.edist u₁ x ≤ (r : ℕ∞) := ha₁d x (by simp)
        have hy : G₁.edist u₁ y ≤ (r : ℕ∞) := ha₁d y (by simp)
        have hxR : G₁.edist u₁ x ≤ (R : ℕ∞) := hx.trans (Nat.cast_le.mpr hr)
        have hyR : G₁.edist u₁ y ≤ (R : ℕ∞) := hy.trans (Nat.cast_le.mpr hr)
        rw [hfwd_mk ⟨x, hxR⟩ ⟨y, hyR⟩]
        refine ⟨(hA ⟨x, hxR⟩ ⟨y, hyR⟩).mp ha₁A, fun z hz => ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · rw [← e.edist_center_eq ⟨x, hxR⟩]; exact hx
        · rw [← e.edist_center_eq ⟨y, hyR⟩]; exact hy
    · rintro ⟨ha₂A, ha₂d⟩
      induction a₂ using Sym2.ind with
      | _ x₂ y₂ =>
        have hx₂ : G₂.edist u₂ x₂ ≤ (r : ℕ∞) := ha₂d x₂ (by simp)
        have hy₂ : G₂.edist u₂ y₂ ≤ (r : ℕ∞) := ha₂d y₂ (by simp)
        have hx₂R : G₂.edist u₂ x₂ ≤ (R : ℕ∞) := hx₂.trans (Nat.cast_le.mpr hr)
        have hy₂R : G₂.edist u₂ y₂ ≤ (R : ℕ∞) := hy₂.trans (Nat.cast_le.mpr hr)
        let x₁ := e.toEquiv.symm ⟨x₂, hx₂R⟩
        let y₁ := e.toEquiv.symm ⟨y₂, hy₂R⟩
        have hex : (e.toEquiv x₁).1 = x₂ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have hey : (e.toEquiv y₁).1 = y₂ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        refine ⟨s(x₁.1, y₁.1), ⟨(hA x₁ y₁).mpr (by rwa [hex, hey]), fun z hz => ?_⟩, ?_⟩
        · rcases Sym2.mem_iff.mp hz with rfl | rfl
          · rw [e.edist_center_eq x₁, hex]; exact hx₂
          · rw [e.edist_center_eq y₁, hey]; exact hy₂
        · rw [hfwd_mk x₁ y₁, hex, hey]
  have hvc_img : ∀ r, r + 1 ≤ R →
      (validBallCovers G₁ A₁ u₁ r).image (Finset.image fwd) = validBallCovers G₂ A₂ u₂ r := by
    intro r hr
    ext C₂
    simp only [Finset.mem_image, mem_validBallCovers_iff]
    constructor
    · rintro ⟨C₁, ⟨hC₁sub, hC₁cov⟩, rfl⟩
      refine ⟨(Finset.image_subset_image hC₁sub).trans (by rw [hbe_img (r +
        1) hr]), fun t₂ ht₂ => ?_⟩
      have ht₂' := ht₂
      rw [mem_ballTriangles_iff] at ht₂'
      have hcl₂ := SimpleGraph.mem_cliqueFinset_iff.mp ht₂'.1
      have ht₂_ball : ∀ z ∈ t₂, G₂.edist u₂ z ≤ (R : ℕ∞) := fun z hz =>
        (mem_ball_succ_of_mem_ballTriangles ht₂ hz).trans (Nat.cast_le.mpr hr)
      -- Pull back triangle `t₂` to `t₁` in `G₁`.
      let t₁ : Finset V₁ := t₂.attach.image fun z => (e.toEquiv.symm ⟨z.1, ht₂_ball z.1 z.2⟩).1
      have ht₁_mem : t₁ ∈ ballTriangles G₁ A₁ u₁ r := by
        rw [mem_ballTriangles_iff, SimpleGraph.mem_cliqueFinset_iff]
        have hinj : Set.InjOn (fun z : {z : V₂ // z ∈ t₂} =>
            (e.toEquiv.symm ⟨z.1, ht₂_ball z.1 z.2⟩).1) (t₂.attach : Set _) := by
          intro a _ c _ heq
          have hsub : e.toEquiv.symm ⟨a.1, ht₂_ball a.1 a.2⟩ =
              e.toEquiv.symm ⟨c.1, ht₂_ball c.1 c.2⟩ := Subtype.ext heq
          have hval : (⟨a.1, ht₂_ball a.1 a.2⟩ : {z : V₂ // G₂.edist u₂ z ≤ (R : ℕ∞)}).1 =
              (⟨c.1, ht₂_ball c.1 c.2⟩ : {z : V₂ // G₂.edist u₂ z ≤ (R : ℕ∞)}).1 :=
            congrArg Subtype.val (e.toEquiv.symm.injective hsub)
          exact Subtype.ext hval
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro a ha c hc hac
          rcases Finset.mem_image.mp ha with ⟨za, _, rfl⟩
          rcases Finset.mem_image.mp hc with ⟨zc, _, rfl⟩
          have hne : za.1 ≠ zc.1 := fun h => hac (by
            have : za = zc := Subtype.ext h; subst this; rfl)
          have hadj₂ : G₂.Adj za.1 zc.1 := hcl₂.1 za.2 zc.2 hne
          have hmap := e.map_adj (e.toEquiv.symm ⟨za.1, ht₂_ball za.1 za.2⟩)
            (e.toEquiv.symm ⟨zc.1, ht₂_ball zc.1 zc.2⟩)
          simp only [Equiv.apply_symm_apply] at hmap
          exact hmap.mpr hadj₂
        · rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hcl₂.2]
        · intro a ha c hc hac
          rcases Finset.mem_image.mp ha with ⟨za, _, rfl⟩
          rcases Finset.mem_image.mp hc with ⟨zc, _, rfl⟩
          have hne : za.1 ≠ zc.1 := fun h => hac (by
            have : za = zc := Subtype.ext h; subst this; rfl)
          have hA₂ := ht₂'.2.1 za.1 za.2 zc.1 zc.2 hne
          have hmap := hA (e.toEquiv.symm ⟨za.1, ht₂_ball za.1 za.2⟩)
            (e.toEquiv.symm ⟨zc.1, ht₂_ball zc.1 zc.2⟩)
          simp only [Equiv.apply_symm_apply] at hmap
          exact hmap.mpr hA₂
        · obtain ⟨e₂, he₂B, he₂cov⟩ := ht₂'.2.2
          have he₂img : e₂ ∈ (ballEdges G₁ A₁ u₁ r).image fwd := by
            rw [hbe_img r (by omega)]; exact he₂B
          obtain ⟨e₁, he₁B, rfl⟩ := Finset.mem_image.mp he₂img
          refine ⟨e₁, he₁B, ?_⟩
          have he₁d := (mem_ballEdges_iff.mp he₁B).2
          induction e₁ using Sym2.ind with
          | _ x y =>
            have hxR : G₁.edist u₁ x ≤ (R : ℕ∞) :=
              (he₁d x (by simp)).trans (Nat.cast_le.mpr (by omega))
            have hyR : G₁.edist u₁ y ≤ (R : ℕ∞) :=
              (he₁d y (by simp)).trans (Nat.cast_le.mpr (by omega))
            rw [hfwd_mk ⟨x, hxR⟩ ⟨y, hyR⟩, edgeCoversTriangle_mk_iff] at he₂cov
            rw [edgeCoversTriangle_mk_iff]
            refine ⟨Finset.mem_image.mpr ⟨⟨_, he₂cov.1⟩, Finset.mem_attach _ _, ?_⟩,
              Finset.mem_image.mpr ⟨⟨_, he₂cov.2⟩, Finset.mem_attach _ _, ?_⟩⟩
            · change (e.toEquiv.symm (e.toEquiv ⟨x, hxR⟩)).1 = x; rw [Equiv.symm_apply_apply]
            · change (e.toEquiv.symm (e.toEquiv ⟨y, hyR⟩)).1 = y; rw [Equiv.symm_apply_apply]
      obtain ⟨e₁, he₁C, he₁cov⟩ := hC₁cov t₁ ht₁_mem
      refine ⟨fwd e₁, Finset.mem_image.mpr ⟨e₁, he₁C, rfl⟩, ?_⟩
      have he₁B := mem_ballEdges_iff.mp (hC₁sub he₁C)
      induction e₁ using Sym2.ind with
      | _ x y =>
        have hxR : G₁.edist u₁ x ≤ (R : ℕ∞) := (he₁B.2 x (by simp)).trans (Nat.cast_le.mpr hr)
        have hyR : G₁.edist u₁ y ≤ (R : ℕ∞) := (he₁B.2 y (by simp)).trans (Nat.cast_le.mpr hr)
        rw [hfwd_mk ⟨x, hxR⟩ ⟨y, hyR⟩, edgeCoversTriangle_mk_iff]
        obtain ⟨hx₁, hy₁⟩ := edgeCoversTriangle_mk_iff.mp he₁cov
        rcases Finset.mem_image.mp hx₁ with ⟨zx, _, hzx⟩
        rcases Finset.mem_image.mp hy₁ with ⟨zy, _, hzy⟩
        have hzx' : (e.toEquiv ⟨x, hxR⟩).1 = zx.1 := by
          have : (⟨x, hxR⟩ : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}) =
              e.toEquiv.symm ⟨zx.1, ht₂_ball zx.1 zx.2⟩ := Subtype.ext hzx.symm
          rw [this, Equiv.apply_symm_apply]
        have hzy' : (e.toEquiv ⟨y, hyR⟩).1 = zy.1 := by
          have : (⟨y, hyR⟩ : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}) =
              e.toEquiv.symm ⟨zy.1, ht₂_ball zy.1 zy.2⟩ := Subtype.ext hzy.symm
          rw [this, Equiv.apply_symm_apply]
        exact ⟨hzx' ▸ zx.2, hzy' ▸ zy.2⟩
    · rintro ⟨hC₂sub, hC₂cov⟩
      let C₁ := (ballEdges G₁ A₁ u₁ (r + 1)).filter fun a₁ => fwd a₁ ∈ C₂
      have hC₁img : C₁.image fwd = C₂ := by
        ext a₂
        simp only [Finset.mem_image, C₁, Finset.mem_filter]
        constructor
        · rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h
        · intro ha₂
          have ha₂B : a₂ ∈ (ballEdges G₁ A₁ u₁ (r + 1)).image fwd := by
            rw [hbe_img (r + 1) hr]; exact hC₂sub ha₂
          obtain ⟨a₁, ha₁B, rfl⟩ := Finset.mem_image.mp ha₂B
          exact ⟨a₁, ⟨ha₁B, ha₂⟩, rfl⟩
      refine ⟨C₁, ⟨Finset.filter_subset _ _, fun t₁ ht₁ => ?_⟩, hC₁img⟩
      have ht₁' := ht₁
      rw [mem_ballTriangles_iff] at ht₁'
      have hcl₁ := SimpleGraph.mem_cliqueFinset_iff.mp ht₁'.1
      have ht₁_ball : ∀ z ∈ t₁, G₁.edist u₁ z ≤ (R : ℕ∞) := fun z hz =>
        (mem_ball_succ_of_mem_ballTriangles ht₁ hz).trans (Nat.cast_le.mpr hr)
      let t₂ : Finset V₂ := t₁.attach.image fun z => (e.toEquiv ⟨z.1, ht₁_ball z.1 z.2⟩).1
      have ht₂_mem : t₂ ∈ ballTriangles G₂ A₂ u₂ r := by
        rw [mem_ballTriangles_iff, SimpleGraph.mem_cliqueFinset_iff]
        have hinj : Set.InjOn (fun z : {z : V₁ // z ∈ t₁} =>
            (e.toEquiv ⟨z.1, ht₁_ball z.1 z.2⟩).1) (t₁.attach : Set _) := by
          intro a _ c _ heq
          have hsub : e.toEquiv ⟨a.1, ht₁_ball a.1 a.2⟩ =
              e.toEquiv ⟨c.1, ht₁_ball c.1 c.2⟩ := Subtype.ext heq
          have hval : (⟨a.1, ht₁_ball a.1 a.2⟩ : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}).1 =
              (⟨c.1, ht₁_ball c.1 c.2⟩ : {z : V₁ // G₁.edist u₁ z ≤ (R : ℕ∞)}).1 :=
            congrArg Subtype.val (e.toEquiv.injective hsub)
          exact Subtype.ext hval
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro a ha c hc hac
          rcases Finset.mem_image.mp ha with ⟨za, _, rfl⟩
          rcases Finset.mem_image.mp hc with ⟨zc, _, rfl⟩
          have hne : za.1 ≠ zc.1 := fun h => hac (by
            have : za = zc := Subtype.ext h; subst this; rfl)
          exact (e.map_adj ⟨za.1, ht₁_ball za.1 za.2⟩ ⟨zc.1, ht₁_ball zc.1 zc.2⟩).mp
            (hcl₁.1 za.2 zc.2 hne)
        · rw [Finset.card_image_of_injOn hinj, Finset.card_attach, hcl₁.2]
        · intro a ha c hc hac
          rcases Finset.mem_image.mp ha with ⟨za, _, rfl⟩
          rcases Finset.mem_image.mp hc with ⟨zc, _, rfl⟩
          have hne : za.1 ≠ zc.1 := fun h => hac (by
            have : za = zc := Subtype.ext h; subst this; rfl)
          exact (hA ⟨za.1, ht₁_ball za.1 za.2⟩ ⟨zc.1, ht₁_ball zc.1 zc.2⟩).mp
            (ht₁'.2.1 za.1 za.2 zc.1 zc.2 hne)
        · obtain ⟨e₁, he₁B, he₁cov⟩ := ht₁'.2.2
          refine ⟨fwd e₁, by rw [← hbe_img r (by omega)]; exact Finset.mem_image.mpr ⟨e₁, he₁B,
            rfl⟩, ?_⟩
          have he₁d := (mem_ballEdges_iff.mp he₁B).2
          induction e₁ using Sym2.ind with
          | _ x y =>
            have hxR : G₁.edist u₁ x ≤ (R : ℕ∞) :=
              (he₁d x (by simp)).trans (Nat.cast_le.mpr (by omega))
            have hyR : G₁.edist u₁ y ≤ (R : ℕ∞) :=
              (he₁d y (by simp)).trans (Nat.cast_le.mpr (by omega))
            obtain ⟨hx₁, hy₁⟩ := edgeCoversTriangle_mk_iff.mp he₁cov
            rw [hfwd_mk ⟨x, hxR⟩ ⟨y, hyR⟩, edgeCoversTriangle_mk_iff]
            exact ⟨Finset.mem_image.mpr ⟨⟨x, hx₁⟩, Finset.mem_attach _ _, rfl⟩,
              Finset.mem_image.mpr ⟨⟨y, hy₁⟩, Finset.mem_attach _ _, rfl⟩⟩
      obtain ⟨e₂, he₂C₂, he₂cov⟩ := hC₂cov t₂ ht₂_mem
      rw [← hC₁img] at he₂C₂
      obtain ⟨e₁, he₁C₁, rfl⟩ := Finset.mem_image.mp he₂C₂
      refine ⟨e₁, he₁C₁, ?_⟩
      have he₁B := mem_ballEdges_iff.mp (Finset.filter_subset _ _ he₁C₁)
      induction e₁ using Sym2.ind with
      | _ x y =>
        have hxR : G₁.edist u₁ x ≤ (R : ℕ∞) := (he₁B.2 x (by simp)).trans (Nat.cast_le.mpr hr)
        have hyR : G₁.edist u₁ y ≤ (R : ℕ∞) := (he₁B.2 y (by simp)).trans (Nat.cast_le.mpr hr)
        rw [hfwd_mk ⟨x, hxR⟩ ⟨y, hyR⟩, edgeCoversTriangle_mk_iff] at he₂cov
        rcases Finset.mem_image.mp he₂cov.1 with ⟨zx, _, hzx⟩
        rcases Finset.mem_image.mp he₂cov.2 with ⟨zy, _, hzy⟩
        have hzx' : zx.1 = x :=
          congrArg Subtype.val (e.toEquiv.injective (Subtype.ext hzx))
        have hzy' : zy.1 = y :=
          congrArg Subtype.val (e.toEquiv.injective (Subtype.ext hzy))
        exact edgeCoversTriangle_mk_iff.mpr ⟨hzx' ▸ zx.2, hzy' ▸ zy.2⟩
  -- Weight and canonical code preservation under `Finset.image fwd`.
  have hwt_img : ∀ r, r + 1 ≤ R → ∀ C₁ ∈ validBallCovers G₁ A₁ u₁ r,
      natEdgeWeight w₂ (C₁.image fwd) = natEdgeWeight w₁ C₁ := by
    intro r hr C₁ hC₁
    rw [mem_validBallCovers_iff] at hC₁
    have hsubR : C₁ ⊆ ballEdges G₁ A₁ u₁ R := hC₁.1.trans fun a ha => by
      rw [mem_ballEdges_iff] at ha ⊢
      exact ⟨ha.1, fun z hz => (ha.2 z hz).trans (Nat.cast_le.mpr hr)⟩
    unfold natEdgeWeight
    rw [Finset.sum_image (hfwd_injOn.mono (Finset.coe_subset.mpr hsubR))]
    exact Finset.sum_congr rfl fun a ha => hfwd_wt a (hsubR ha)
  have hcode_img : ∀ r, r + 1 ≤ R → ∀ C₁ ∈ validBallCovers G₁ A₁ u₁ r,
      edgeSetCode id₂ (C₁.image fwd) = edgeSetCode id₁ C₁ := by
    intro r hr C₁ hC₁
    rw [mem_validBallCovers_iff] at hC₁
    have hsubR : C₁ ⊆ ballEdges G₁ A₁ u₁ R := hC₁.1.trans fun a ha => by
      rw [mem_ballEdges_iff] at ha ⊢
      exact ⟨ha.1, fun z hz => (ha.2 z hz).trans (Nat.cast_le.mpr hr)⟩
    unfold edgeSetCode
    congr 1
    rw [Finset.image_image]
    exact Finset.image_congr fun a ha => hfwd_key a (hsubR ha)
  have hbw_eq : ∀ r, r + 1 ≤ R → ballOptWeight G₁ w₁ A₁ u₁ r = ballOptWeight G₂ w₂ A₂ u₂ r := by
    intro r hr
    dsimp only [ballOptWeight]
    have himg : (validBallCovers G₁ A₁ u₁ r).image (natEdgeWeight w₁) =
        (validBallCovers G₂ A₂ u₂ r).image (natEdgeWeight w₂) := by
      rw [← hvc_img r hr, Finset.image_image]
      exact Finset.image_congr fun C₁ hC₁ => (hwt_img r hr C₁ hC₁).symm
    congr 1
  have hbc_eq : ∀ r, r + 1 ≤ R →
      (ballOptCover G₁ id₁ w₁ A₁ u₁ r).image fwd = ballOptCover G₂ id₂ w₂ A₂ u₂ r := by
    intro r hr
    apply edgeSetCode_injective hid₂
    have hspec₁ := ballOptCover_spec G₁ id₁ w₁ A₁ u₁ r
    have hspec₂ := ballOptCover_spec G₂ id₂ w₂ A₂ u₂ r
    rw [hcode_img r hr _ hspec₁.1]
    have hle₁ : edgeSetCode id₂ (ballOptCover G₂ id₂ w₂ A₂ u₂ r) ≤
        edgeSetCode id₁ (ballOptCover G₁ id₁ w₁ A₁ u₁ r) := by
      rw [← hcode_img r hr _ hspec₁.1]
      apply edgeSetCode_ballOptCover_le G₂ id₂ w₂ A₂ u₂ r
      · rw [← hvc_img r hr]; exact Finset.mem_image.mpr ⟨_, hspec₁.1, rfl⟩
      · rw [hwt_img r hr _ hspec₁.1, hspec₁.2, hbw_eq r hr]
    have hle₂ : edgeSetCode id₁ (ballOptCover G₁ id₁ w₁ A₁ u₁ r) ≤
        edgeSetCode id₂ (ballOptCover G₂ id₂ w₂ A₂ u₂ r) := by
      have hmem₂ : ballOptCover G₂ id₂ w₂ A₂ u₂ r ∈
          (validBallCovers G₁ A₁ u₁ r).image (Finset.image fwd) := by
        rw [hvc_img r hr]; exact hspec₂.1
      obtain ⟨C₁, hC₁, hC₁img⟩ := Finset.mem_image.mp hmem₂
      have hC₁w : natEdgeWeight w₁ C₁ = ballOptWeight G₁ w₁ A₁ u₁ r := by
        rw [← hwt_img r hr C₁ hC₁, hC₁img, hspec₂.2, ← hbw_eq r hr]
      have h1 := edgeSetCode_ballOptCover_le G₁ id₁ w₁ A₁ u₁ r hC₁ hC₁w
      rwa [← hcode_img r hr C₁ hC₁, hC₁img] at h1
    exact le_antisymm hle₂ hle₁
  have hrad : carveRadius G₁ w₁ J ε A₁ u₁ = carveRadius G₂ w₂ J ε A₂ u₂ :=
    carveRadius_congr fun r hr => hbw_eq r (by omega)
  have hr_le : carveRadius G₁ w₁ J ε A₁ u₁ ≤ 2 * J + 1 := (carveRadius_bounds G₁ w₁ J ε A₁ u₁).2
  refine ⟨hrad, ?_, ?_⟩
  · intro x y
    rw [← hrad, ← hbe_img _ (by omega)]
    constructor
    · intro h; rw [← hfwd_mk x y]; exact Finset.mem_image.mpr ⟨_, h, rfl⟩
    · intro h
      obtain ⟨a₁, ha₁, haeq⟩ := Finset.mem_image.mp h
      have ha₁R : a₁ ∈ ballEdges G₁ A₁ u₁ R := by
        rw [mem_ballEdges_iff] at ha₁ ⊢
        exact ⟨ha₁.1, fun z hz => (ha₁.2 z hz).trans (Nat.cast_le.mpr (by omega))⟩
      have hxyR : s(x.1, y.1) ∈ ballEdges G₁ A₁ u₁ R := by
        rw [mem_ballEdges_iff]
        refine ⟨(hA x y).mpr ?_, fun z hz => ?_⟩
        · have h2 : fwd a₁ ∈ ballEdges G₂ A₂ u₂ (carveRadius G₁ w₁ J ε A₁ u₁) := by
            rw [← hbe_img _ (by omega)]; exact Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩
          rw [haeq] at h2; exact ballEdges_subset _ _ _ _ h2
        · rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact x.2
          · exact y.2
      have heq : a₁ = s(x.1, y.1) := hfwd_injOn ha₁R hxyR (haeq.trans (hfwd_mk x y).symm)
      exact heq ▸ ha₁
  · intro x y
    rw [hbw_eq 1 (by omega), ← hrad]
    split_ifs with h0
    · simp
    · rw [← hbc_eq _ (by omega)]
      constructor
      · intro h; rw [← hfwd_mk x y]; exact Finset.mem_image.mpr ⟨_, h, rfl⟩
      · intro h
        obtain ⟨a₁, ha₁, haeq⟩ := Finset.mem_image.mp h
        have hspec₁ := (ballOptCover_spec G₁ id₁ w₁ A₁ u₁ (carveRadius G₁ w₁ J ε A₁ u₁)).1
        rw [mem_validBallCovers_iff] at hspec₁
        have ha₁B := hspec₁.1 ha₁
        have ha₁R : a₁ ∈ ballEdges G₁ A₁ u₁ R := by
          rw [mem_ballEdges_iff] at ha₁B ⊢
          exact ⟨ha₁B.1, fun z hz => (ha₁B.2 z hz).trans (Nat.cast_le.mpr (by omega))⟩
        have hxyR : s(x.1, y.1) ∈ ballEdges G₁ A₁ u₁ R := by
          rw [mem_ballEdges_iff]
          refine ⟨(hA x y).mpr ?_, fun z hz => ?_⟩
          · have h2 : fwd a₁ ∈ ballEdges G₂ A₂ u₂ (carveRadius G₁ w₁ J ε A₁ u₁ + 1) := by
              rw [← hbe_img _ (by omega)]; exact Finset.mem_image.mpr ⟨a₁, ha₁B, rfl⟩
            rw [haeq] at h2; exact ballEdges_subset _ _ _ _ h2
          · rcases Sym2.mem_iff.mp hz with rfl | rfl
            · exact x.2
            · exact y.2
        have heq : a₁ = s(x.1, y.1) := hfwd_injOn ha₁R hxyR (haeq.trans (hfwd_mk x y).symm)
        exact heq ▸ ha₁


end BallCarvingLocality

end Papers.arxiv_2402_13985
