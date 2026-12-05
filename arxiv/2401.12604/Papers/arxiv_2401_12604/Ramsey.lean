module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.BiRamseyBounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ramsey, BiRamsey, and the Pecking Order

This module formalizes Section 3 (and the black-box refutation of Conjecture `conj:ramsey-ppp`
from Section 1) of *On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604):
`K-Ramsey`, `K-BiRamsey`, Lemma `lem:pigeon2ramsey`, Theorem `thm:ramseyinstantiated`,
Corollary `cor:ramsey-ppp`, Theorem `thm:ramsey-pigeon`, and Lemma `lem:biramsey-pap`.

## Main definitions

* `RamseyOut`, `ramseyRel`, `biRamseyRel`, `ramseyFamily`, `biRamseyFamily`,
  `biRamseyWeakFamily`: the `K-Ramsey` and `K-BiRamsey` query total search problems.
* `GoldbergPapadimitriouConjecture`: the black-box conjecture `ramseyFamily ∈ PPPdt`.

## Main results

* `pigeonToRamseyRed`, `pigeonToBiRamseyRed`: Lemma `lem:pigeon2ramsey` (`main.tex:840`).
* `exists_pigeonToRamsey_of_erdos`: Theorem `thm:ramseyinstantiated` (`main.tex:310`).
* `ramseyFamily_not_mem_SAPdt`, `biRamseyFamily_not_mem_SAPdt`: Corollary `cor:ramsey-ppp`.
* `ramseyFamily_not_mem_PPPdt`: Theorem `thm:ramsey-pigeon` (`main.tex:283`).
* `biRamseyWeakFamily_mem_PAPdt`: Lemma `lem:biramsey-pap` (`main.tex:887`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib

/-! ### `K-Ramsey` and `K-BiRamsey` Query Total Search Problems -/

/-- Solution type for `K-Ramsey` on `Fin N` (Section 2): either a certificate that the adjacency
matrix is not a valid simple undirected graph (self-loop or asymmetric edge), or a `K`-clique or
`K`-independent set. -/
inductive RamseyOut (N : ℕ) : Type
  | selfLoop (u : Fin N)
  | asymmetric (u v : Fin N)
  | clique (S : Finset (Fin N))
  | indep (S : Finset (Fin N))
  deriving DecidableEq

instance instFintypeRamseyOut (N : ℕ) : Fintype (RamseyOut N) :=
  Fintype.ofEquiv ((Fin N ⊕ Fin N × Fin N) ⊕ (Finset (Fin N) ⊕ Finset (Fin N)))
    { toFun := fun
        | .inl (.inl u) => .selfLoop u
        | .inl (.inr (u, v)) => .asymmetric u v
        | .inr (.inl S) => .clique S
        | .inr (.inr S) => .indep S
      invFun := fun
        | .selfLoop u => .inl (.inl u)
        | .asymmetric u v => .inl (.inr (u, v))
        | .clique S => .inr (.inl S)
        | .indep S => .inr (.inr S)
      left_inv := fun
        | .inl (.inl _) => rfl
        | .inl (.inr (_, _)) => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr _) => rfl
      right_inv := fun
        | .selfLoop _ => rfl
        | .asymmetric _ _ => rfl
        | .clique _ => rfl
        | .indep _ => rfl }

/-- Decode a flat Boolean vector on `Fin (N * N)` into a matrix `Fin N → Fin N → Bool`. -/
@[expose] def adjMatrix {N : ℕ} (x : Fin (N * N) → Bool) (u v : Fin N) : Bool :=
  x (finProdFinEquiv (u, v))

/-- The `K-Ramsey` query search relation on `N` vertices (`main.tex:680`). -/
def ramseyRel (N K : ℕ) : QueryRel (Fin (N * N)) (RamseyOut N) :=
  fun x o =>
    match o with
    | .selfLoop u => adjMatrix x u u = true
    | .asymmetric u v => adjMatrix x u v ≠ adjMatrix x v u
    | .clique S => S.card = K ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adjMatrix x u v = true
    | .indep S => S.card = K ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → adjMatrix x u v = false

/-- Totality of `ramseyRel N K` whenever `SimpleGraph.ramseyNumber K K ≤ N`. -/
theorem isTotal_ramseyRel {N K : ℕ} (h : SimpleGraph.ramseyNumber K K ≤ N) :
    IsTotal (ramseyRel N K) := by
  classical
  intro x
  by_cases hloop : ∃ u : Fin N, adjMatrix x u u = true
  · obtain ⟨u, hu⟩ := hloop; exact ⟨.selfLoop u, hu⟩
  by_cases hasym : ∃ u v : Fin N, adjMatrix x u v ≠ adjMatrix x v u
  · obtain ⟨u, v, huv⟩ := hasym; exact ⟨.asymmetric u v, huv⟩
  push Not at hloop hasym
  let G : SimpleGraph (Fin N) :=
    { Adj := fun u v => adjMatrix x u v = true
      symm := ⟨fun u v huv => by rw [← hasym u v]; exact huv⟩
      loopless := ⟨fun u hu => hloop u hu⟩ }
  have hcard : SimpleGraph.ramseyNumber K K ≤ Fintype.card (Fin N) := by simpa using h
  rcases SimpleGraph.ramseyNumber_le_card_iff.mp hcard G with ⟨S, hS⟩ | ⟨S, hS⟩
  · refine ⟨.clique S, hS.card_eq, fun u hu v hv huv => hS.1 hu hv huv⟩
  · refine ⟨.indep S, hS.card_eq, fun u hu v hv huv => ?_⟩
    have hna : ¬ G.Adj u v := hS.1 hu hv huv
    cases hval : adjMatrix x u v
    · rfl
    · exact False.elim (hna hval)

/-- The `K-BiRamsey` query search relation on `(N, N)` vertices (`main.tex:690`). -/
def biRamseyRel (N K : ℕ) : QueryRel (Fin (N * N)) (Finset (Fin N) × Finset (Fin N)) :=
  fun x UV =>
    IsBiClique (adjMatrix x) K UV.1 UV.2 ∨ IsBiIndepSet (adjMatrix x) K UV.1 UV.2

/-- Totality of `biRamseyRel N K` whenever `biRamseyNumber K K ≤ N`. -/
theorem isTotal_biRamseyRel {N K : ℕ} (h : biRamseyNumber K K ≤ N) :
    IsTotal (biRamseyRel N K) := by
  intro x
  rcases hasBiRamseyProp_of_biRamseyNumber_le h (adjMatrix x) with ⟨U, V, hbc⟩ | ⟨U, V, hbi⟩
  · exact ⟨(U, V), Or.inl hbc⟩
  · exact ⟨(U, V), Or.inr hbi⟩

/-- Helper: `SimpleGraph.ramseyNumber (n / 2) (n / 2) ≤ 2 ^ n` for all `n : ℕ`. -/
theorem ramseyNumber_half_le_two_pow (n : ℕ) :
    SimpleGraph.ramseyNumber (n / 2) (n / 2) ≤ 2 ^ n := by
  calc SimpleGraph.ramseyNumber (n / 2) (n / 2)
      ≤ 4 ^ (n / 2 - 1) := SimpleGraph.ramseyNumber_le_four_pow (n / 2)
    _ ≤ 4 ^ (n / 2) := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    _ = 2 ^ (2 * (n / 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)

/-- Helper: `biRamseyNumber (n / 2) (n / 2) ≤ 2 ^ n` for all `n : ℕ`. -/
theorem biRamseyNumber_half_le_two_pow (n : ℕ) :
    biRamseyNumber (n / 2) (n / 2) ≤ 2 ^ n := by
  calc biRamseyNumber (n / 2) (n / 2)
      ≤ 4 ^ (n / 2) := biRamseyNumber_le_four_pow (n / 2)
    _ = 2 ^ (2 * (n / 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)

/-- The canonical `(n/2)-Ramsey` query search family on `N = 2 ^ n` vertices (`main.tex:698`). -/
def ramseyFamily : SearchFamily where
  inputLen n := 2 ^ n * 2 ^ n
  Out n := RamseyOut (2 ^ n)
  rel n := ramseyRel (2 ^ n) (n / 2)
  total n := isTotal_ramseyRel (ramseyNumber_half_le_two_pow n)

/-- The canonical `(n/2)-BiRamsey` query search family on `(2 ^ n, 2 ^ n)` vertices. -/
def biRamseyFamily : SearchFamily where
  inputLen n := 2 ^ n * 2 ^ n
  Out n := Finset (Fin (2 ^ n)) × Finset (Fin (2 ^ n))
  rel n := biRamseyRel (2 ^ n) (n / 2)
  total n := isTotal_biRamseyRel (biRamseyNumber_half_le_two_pow n)

/-- **Conjecture `conj:ramsey-ppp`** (Goldberg & Papadimitriou, black-box version):
`Ramsey^{dt} ∈ PPP^{dt}`. Disproved in `ramseyFamily_not_mem_PPPdt` (`thm:ramsey-pigeon`). -/
def GoldbergPapadimitriouConjecture : Prop :=
  ramseyFamily ∈ PPPdt

/-! ### Graph Hash Product Reductions (Lemma `lem:pigeon2ramsey`,
  Theorem `thm:ramseyinstantiated`) -/

/-- Querying a list of pigeons `ps : List (Fin M)` simultaneously and applying a post-processing
function `post : (Fin M → Fin N) → O`. Depth is `≤ ps.length * bitWidth N`. -/
private def queryPigeonsTree {M N : ℕ} {O : Type*} (hN : 0 < N) (ps : List (Fin M))
    (post : (Fin M → Fin N) → O) : DecisionTree (Fin (M * bitWidth N)) O :=
  dtQueryList (fun x => post (decodeMap hN x))
    (ps.flatMap fun p => (List.finRange (bitWidth N)).map fun b => finProdFinEquiv (p, b))
    (fun _ => false)

private theorem depth_queryPigeonsTree_le {M N : ℕ} {O : Type*} (hN : 0 < N)
    (ps : List (Fin M)) (post : (Fin M → Fin N) → O) :
    (queryPigeonsTree hN ps post).depth ≤ ps.length * bitWidth N := by
  unfold queryPigeonsTree
  rw [depth_dtQueryList]
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
      List.length_cons]
    have hmul : (ps.length + 1) * bitWidth N = bitWidth N + ps.length * bitWidth N := by ring
    omega

private theorem eval_queryPigeonsTree {M N : ℕ} {O : Type*} (hN : 0 < N)
    (ps : List (Fin M)) (post : (Fin M → Fin N) → O)
    (hdep : ∀ h₁ h₂ : Fin M → Fin N, (∀ p ∈ ps, h₁ p = h₂ p) → post h₁ = post h₂)
    (x : Fin (M * bitWidth N) → Bool) :
    (queryPigeonsTree hN ps post).eval x = post (decodeMap hN x) := by
  unfold queryPigeonsTree
  rw [eval_dtQueryList]
  apply hdep
  intro p hp
  rw [decodeMap_apply, decodeMap_apply]
  congr 1; funext b
  have hmem : finProdFinEquiv (p, b) ∈
      ps.flatMap fun p' => (List.finRange (bitWidth N)).map fun b' => finProdFinEquiv (p', b') :=
    List.mem_flatMap.mpr ⟨p, hp, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
  simp [hmem]

/-- Deterministic extraction of a `t`-collision from a subset `S : Finset (Fin M)` using `h`. -/
private noncomputable def extractCollision {M N : ℕ} (t : ℕ) (S : Finset (Fin M))
    (h : Fin M → Fin N) : Finset (Fin M) :=
  by
    classical
    exact if hex : ∃ y : Fin N, t ≤ (S.filter fun p => h p = y).card then
      takeFinset t (S.filter fun p => h p = Classical.choose hex)
    else
      ∅

private theorem extractCollision_depends_only {M N : ℕ} (t : ℕ) (S : Finset (Fin M))
    (h₁ h₂ : Fin M → Fin N) (heq : ∀ p ∈ S, h₁ p = h₂ p) :
    extractCollision t S h₁ = extractCollision t S h₂ := by
  classical
  have hfilt : ∀ y : Fin N, S.filter (fun p => h₁ p = y) = S.filter (fun p => h₂ p = y) := by
    intro y; ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, h1⟩ => ⟨hp, heq p hp ▸ h1⟩, fun ⟨hp, h2⟩ => ⟨hp, (heq p hp).symm ▸ h2⟩⟩
  simp only [extractCollision, hfilt]

private theorem extractCollision_spec {M N : ℕ} {t K : ℕ} (ht : 1 ≤ t) (hK : 2 ≤ K)
    (S : Finset (Fin M)) (h : Fin M → Fin N)
    (hS : t * (K - 1) ≤ S.card) (himg : (S.image h).card ≤ K - 1) :
    IsTCollision t h (extractCollision t S h) := by
  classical
  have hmul : (S.image h).card * (t - 1) < S.card := by
    have h1 : (S.image h).card * (t - 1) ≤ (K - 1) * (t - 1) := Nat.mul_le_mul_right _ himg
    have h2 : (K - 1) * (t - 1) < (K - 1) * t :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h3 : (K - 1) * t = t * (K - 1) := Nat.mul_comm _ _
    omega
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := h) (fun p hp => Finset.mem_image_of_mem h hp) hmul
  have hex : ∃ y : Fin N, t ≤ (S.filter fun p => h p = y).card := ⟨y₀, by omega⟩
  have hspec : t ≤ (S.filter fun p => h p = Classical.choose hex).card := Classical.choose_spec hex
  unfold extractCollision
  simp only [hex, ↓reduceDIte]
  refine ⟨card_takeFinset hspec, Classical.choose hex, fun p hp => ?_⟩
  exact (Finset.mem_filter.mp (takeFinset_subset t _ hp)).2

/-- **Lemma `lem:pigeon2ramsey`** (`main.tex:840`, Ramsey version): given a `K`-Ramsey graph `G₀`
on `Fin N` (`0 < N`), for any `t ≥ 1` and `K' ≥ t * (K - 1)`, there is a decision-tree reduction
from `t-Pigeon^M_N` to `K'-Ramsey` on `M` vertices of depth `≤ max 2 K' * bitWidth N`. -/
noncomputable def pigeonToRamseyReduction {M N t K K' : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (G₀ : SimpleGraph (Fin N)) (hG₀ : IsKRamsey G₀ K) (hK' : t * (K - 1) ≤ K') :
    DTReduction (pigeonRel t M N hN) (ramseyRel M K') := by
  classical
  exact
    { f := fun idx =>
        let uv := finProdFinEquiv.symm idx
        queryPigeonsTree hN [uv.1, uv.2] fun h =>
          decide (uv.1 ≠ uv.2 ∧ (h uv.1 = h uv.2 ∨ G₀.Adj (h uv.1) (h uv.2)))
      g := fun o =>
        match o with
        | .clique S => queryPigeonsTree hN S.toList (extractCollision t S)
        | .indep S => queryPigeonsTree hN S.toList (extractCollision t S)
        | _ => .leaf ∅
      correct := fun x o ho => by
        let h := decodeMap hN x
        have hK2 : 2 ≤ K := by
          by_contra hlt
          push Not at hlt
          interval_cases K
          · exact hG₀.1 ∅ (by simp)
          · exact hG₀.1 {⟨0, hN⟩} (by simp [SimpleGraph.isNClique_iff])
        have hadj : ∀ u v : Fin M,
            adjMatrix (fun idx =>
              (queryPigeonsTree hN [(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2]
                fun h' => decide ((finProdFinEquiv.symm idx).1 ≠ (finProdFinEquiv.symm idx).2 ∧
                  (h' (finProdFinEquiv.symm idx).1 = h' (finProdFinEquiv.symm idx).2 ∨
                    G₀.Adj (h' (finProdFinEquiv.symm idx).1)
                      (h' (finProdFinEquiv.symm idx).2)))).eval x) u v =
            decide (u ≠ v ∧ (h u = h v ∨ G₀.Adj (h u) (h v))) := by
          intro u v
          unfold adjMatrix
          simp only [Equiv.symm_apply_apply]
          rw [eval_queryPigeonsTree hN [u, v] _ (fun h₁ h₂ heq => by
            rw [heq u (by simp), heq v (by simp)])]
        cases o with
        | selfLoop u =>
          dsimp [ramseyRel] at ho
          rw [hadj u u] at ho
          simp at ho
        | asymmetric u v =>
          dsimp [ramseyRel] at ho
          rw [hadj u v, hadj v u] at ho
          exfalso; apply ho
          have hsym : (u ≠ v ∧ (h u = h v ∨ G₀.Adj (h u) (h v))) ↔
              (v ≠ u ∧ (h v = h u ∨ G₀.Adj (h v) (h u))) := by
            constructor <;> rintro ⟨hne, heq | had⟩
            · exact ⟨hne.symm, Or.inl heq.symm⟩
            · exact ⟨hne.symm, Or.inr had.symm⟩
            · exact ⟨hne.symm, Or.inl heq.symm⟩
            · exact ⟨hne.symm, Or.inr had.symm⟩
          simp [hsym]
        | clique S =>
          dsimp [ramseyRel] at ho
          obtain ⟨hScard, hSclq⟩ := ho
          have himg_clq : G₀.IsClique (S.image h : Set (Fin N)) := by
            intro y₁ hy₁ y₂ hy₂ hne
            obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
            obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
            have hu_ne : u₁ ≠ u₂ := fun heq => hne (congrArg h heq)
            have he := hSclq u₁ hu₁ u₂ hu₂ hu_ne
            rw [hadj u₁ u₂, decide_eq_true_eq] at he
            rcases he.2 with heq | had
            · exact False.elim (hne heq)
            · exact had
          have himg_lt : (S.image h).card < K := by
            by_contra hge
            push Not at hge
            obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
            exact hG₀.1 T ⟨fun a ha b hb hab => himg_clq (hTsub ha) (hTsub hb) hab, hTcard⟩
          dsimp only
          rw [eval_queryPigeonsTree hN S.toList (extractCollision t S) (fun h₁ h₂ heq =>
            extractCollision_depends_only t S h₁ h₂ fun p hp => heq p (Finset.mem_toList.mpr hp))]
          exact extractCollision_spec ht hK2 S h (by omega) (by omega)
        | indep S =>
          dsimp [ramseyRel] at ho
          obtain ⟨hScard, hSind⟩ := ho
          have himg_ind : G₀.IsIndepSet (S.image h : Set (Fin N)) := by
            intro y₁ hy₁ y₂ hy₂ hne
            obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
            obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
            have hu_ne : u₁ ≠ u₂ := fun heq => hne (congrArg h heq)
            have he := hSind u₁ hu₁ u₂ hu₂ hu_ne
            rw [hadj u₁ u₂, decide_eq_false_iff_not] at he
            intro had
            exact he ⟨hu_ne, Or.inr had⟩
          have himg_lt : (S.image h).card < K := by
            by_contra hge
            push Not at hge
            obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
            exact hG₀.2 T ⟨fun a ha b hb hab => himg_ind (hTsub ha) (hTsub hb) hab, hTcard⟩
          dsimp only
          rw [eval_queryPigeonsTree hN S.toList (extractCollision t S) (fun h₁ h₂ heq =>
            extractCollision_depends_only t S h₁ h₂ fun p hp => heq p (Finset.mem_toList.mpr hp))]
          exact extractCollision_spec ht hK2 S h (by omega) (by omega) }

/-- Trimmed-output version of `pigeonToRamseyReduction` with unconditional depth bound
`max 2 K' * bitWidth N` (Lemma `lem:pigeon2ramsey`, `main.tex:840`). -/
noncomputable def pigeonToRamseyRed {M N t K K' : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (G₀ : SimpleGraph (Fin N)) (hG₀ : IsKRamsey G₀ K) (hK' : t * (K - 1) ≤ K') :
    DTReduction (pigeonRel t M N hN) (ramseyRel M K') := by
  classical
  exact
    { f := fun idx =>
        let uv := finProdFinEquiv.symm idx
        queryPigeonsTree hN [uv.1, uv.2] fun h =>
          decide (uv.1 ≠ uv.2 ∧ (h uv.1 = h uv.2 ∨ G₀.Adj (h uv.1) (h uv.2)))
      g := fun o =>
        match o with
        | .clique S =>
          if S.card = K' then queryPigeonsTree hN S.toList (extractCollision t S) else .leaf ∅
        | .indep S =>
          if S.card = K' then queryPigeonsTree hN S.toList (extractCollision t S) else .leaf ∅
        | _ => .leaf ∅
      correct := fun x o ho => by
        let base := pigeonToRamseyReduction (M := M) hN ht G₀ hG₀ hK'
        have hbase := base.correct x o ho
        cases o with
        | selfLoop u => exact hbase
        | asymmetric u v => exact hbase
        | clique S =>
          have hcard : S.card = K' := ho.1
          simpa [base, pigeonToRamseyReduction, hcard] using hbase
        | indep S =>
          have hcard : S.card = K' := ho.1
          simpa [base, pigeonToRamseyReduction, hcard] using hbase }

theorem isDepthBounded_pigeonToRamseyRed {M N t K K' : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (G₀ : SimpleGraph (Fin N)) (hG₀ : IsKRamsey G₀ K) (hK' : t * (K - 1) ≤ K') :
    (pigeonToRamseyRed (M := M) hN ht G₀ hG₀ hK').IsDepthBounded (max 2 K' * bitWidth N) := by
  classical
  refine ⟨fun idx => ?_, fun o => ?_⟩
  · dsimp only [pigeonToRamseyRed]
    calc (queryPigeonsTree hN _ _).depth
        ≤ 2 * bitWidth N := (depth_queryPigeonsTree_le hN _ _).trans_eq (by simp)
      _ ≤ max 2 K' * bitWidth N := Nat.mul_le_mul_right _ (le_max_left 2 K')
  · cases o with
    | selfLoop _ => simp [pigeonToRamseyRed]
    | asymmetric _ _ => simp [pigeonToRamseyRed]
    | clique S =>
      dsimp only [pigeonToRamseyRed]
      split_ifs with hcard
      · calc (queryPigeonsTree hN S.toList _).depth
            ≤ S.toList.length * bitWidth N := depth_queryPigeonsTree_le hN _ _
          _ = K' * bitWidth N := by rw [Finset.length_toList, hcard]
          _ ≤ max 2 K' * bitWidth N := Nat.mul_le_mul_right _ (le_max_right 2 K')
      · simp
    | indep S =>
      dsimp only [pigeonToRamseyRed]
      split_ifs with hcard
      · calc (queryPigeonsTree hN S.toList _).depth
            ≤ S.toList.length * bitWidth N := depth_queryPigeonsTree_le hN _ _
          _ = K' * bitWidth N := by rw [Finset.length_toList, hcard]
          _ ≤ max 2 K' * bitWidth N := Nat.mul_le_mul_right _ (le_max_right 2 K')
      · simp

/-- **Lemma `lem:pigeon2ramsey`** (`main.tex:840`, BiRamsey version): given a `K`-BiRamsey graph
`E₀` on `(Fin N, Fin N)` (`0 < N`), for any `t ≥ 1` and `K' ≥ t * (K - 1)`, there is a
decision-tree reduction from `t-Pigeon^M_N` to `K'-BiRamsey` on `(M, M)` vertices of depth
`≤ (2 * max 1 K') * bitWidth N`. -/
noncomputable def pigeonToBiRamseyRed {M N t K K' : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (E₀ : Fin N → Fin N → Bool) (hE₀ : IsKBiRamsey E₀ K) (hK' : t * (K - 1) ≤ K') :
    DTReduction (pigeonRel t M N hN) (biRamseyRel M K') := by
  classical
  exact
    { f := fun idx =>
        let uv := finProdFinEquiv.symm idx
        queryPigeonsTree hN [uv.1, uv.2] fun h => E₀ (h uv.1) (h uv.2)
      g := fun UV =>
        if UV.1.card = K' ∧ UV.2.card = K' then
          queryPigeonsTree hN (UV.1.toList ++ UV.2.toList) fun h =>
            if (UV.1.image h).card ≤ K - 1 then extractCollision t UV.1 h
            else extractCollision t UV.2 h
        else .leaf ∅
      correct := fun x UV hUV => by
        let h := decodeMap hN x
        have hK2 : 2 ≤ K := by
          by_contra hlt
          push Not at hlt
          interval_cases K
          · exact hE₀.1 ∅ ∅ (by simp [isBiClique_iff])
          · let u₀ : Fin N := ⟨0, hN⟩
            cases hval : E₀ u₀ u₀
            · exact hE₀.2 {u₀} {u₀} (by simp [isBiIndepSet_iff, hval])
            · exact hE₀.1 {u₀} {u₀} (by simp [isBiClique_iff, hval])
        have hadj : ∀ u v : Fin M,
            adjMatrix (fun idx =>
              (queryPigeonsTree hN [(finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2]
                fun h' => E₀ (h' (finProdFinEquiv.symm idx).1)
                  (h' (finProdFinEquiv.symm idx).2)).eval x) u v = E₀ (h u) (h v) := by
          intro u v
          unfold adjMatrix
          simp only [Equiv.symm_apply_apply]
          rw [eval_queryPigeonsTree hN [u, v] _ (fun h₁ h₂ heq => by
            rw [heq u (by simp), heq v (by simp)])]
        have hcards : UV.1.card = K' ∧ UV.2.card = K' := by
          rcases hUV with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩
        have hsmall : (UV.1.image h).card ≤ K - 1 ∨ (UV.2.image h).card ≤ K - 1 := by
          by_contra hboth
          push Not at hboth
          have h1 : K ≤ (UV.1.image h).card := by omega
          have h2 : K ≤ (UV.2.image h).card := by omega
          obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h1
          obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq h2
          rcases hUV with ⟨_, _, hall⟩ | ⟨_, _, hall⟩
          · refine hE₀.1 A B ⟨hAcard, hBcard, fun a ha b hb => ?_⟩
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hAsub ha)
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hBsub hb)
            have := hall u hu v hv
            rwa [hadj u v] at this
          · refine hE₀.2 A B ⟨hAcard, hBcard, fun a ha b hb => ?_⟩
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hAsub ha)
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hBsub hb)
            have := hall u hu v hv
            rwa [hadj u v] at this
        simp only [hcards, and_self, ↓reduceIte]
        rw [eval_queryPigeonsTree hN (UV.1.toList ++ UV.2.toList) _
          (fun h₁ h₂ heq => by
            have heq1 : ∀ p ∈ UV.1, h₁ p = h₂ p := fun p hp =>
              heq p (List.mem_append_left _ (Finset.mem_toList.mpr hp))
            have heq2 : ∀ p ∈ UV.2, h₁ p = h₂ p := fun p hp =>
              heq p (List.mem_append_right _ (Finset.mem_toList.mpr hp))
            have himg1 : UV.1.image h₁ = UV.1.image h₂ := Finset.image_congr heq1
            rw [himg1, extractCollision_depends_only t UV.1 h₁ h₂ heq1,
              extractCollision_depends_only t UV.2 h₁ h₂ heq2])]
        split_ifs with h1le
        · exact extractCollision_spec ht hK2 UV.1 h (by omega) h1le
        · have h1le' : ¬ (UV.1.image h).card ≤ K - 1 := h1le
          have h2le : (UV.2.image h).card ≤ K - 1 := by rcases hsmall with h1 | h2 <;> omega
          exact extractCollision_spec ht hK2 UV.2 h (by omega) h2le }

theorem isDepthBounded_pigeonToBiRamseyRed {M N t K K' : ℕ} (hN : 0 < N) (ht : 1 ≤ t)
    (E₀ : Fin N → Fin N → Bool) (hE₀ : IsKBiRamsey E₀ K) (hK' : t * (K - 1) ≤ K') :
    (pigeonToBiRamseyRed (M := M) hN ht E₀ hE₀ hK').IsDepthBounded
      (2 * max 1 K' * bitWidth N) := by
  classical
  refine ⟨fun idx => ?_, fun UV => ?_⟩
  · dsimp only [pigeonToBiRamseyRed]
    calc (queryPigeonsTree hN _ _).depth
        ≤ 2 * bitWidth N := (depth_queryPigeonsTree_le hN _ _).trans_eq (by simp)
      _ ≤ 2 * max 1 K' * bitWidth N := by
          have : 1 ≤ max 1 K' := le_max_left 1 K'
          nlinarith
  · dsimp only [pigeonToBiRamseyRed]
    split_ifs with hcards
    · calc (queryPigeonsTree hN (UV.1.toList ++ UV.2.toList) _).depth
          ≤ (UV.1.toList ++ UV.2.toList).length * bitWidth N := depth_queryPigeonsTree_le hN _ _
        _ = (K' + K') * bitWidth N := by
            rw [List.length_append, Finset.length_toList, Finset.length_toList, hcards.1, hcards.2]
        _ ≤ 2 * max 1 K' * bitWidth N := by
            have : K' ≤ max 1 K' := le_max_right 1 K'
            nlinarith
    · simp

/-- **Theorem `thm:ramseyinstantiated`** (`main.tex:310`, Ramsey & BiRamsey):
for `4 ≤ N` (`N = 2^n`, `n ≥ 2`) and `M ≥ 2 ^ (2 * t * (2 * bitWidth N - 1))` (equivalently
`2 * t * (2 * log N - 1) ≤ log M`, i.e., `M ≥ N ^ (4t) / 4 ^ t` when `N` is a power of 2),
`t-Pigeon^M_N` decision-tree reduces to `(Nat.log 2 M / 2)-Ramsey` and `(Nat.log 2 M / 2)-BiRamsey`
in depth `O(log M * log N)`. -/
theorem exists_pigeonToRamsey_of_erdos {M N t : ℕ} (hN4 : 4 ≤ N) (ht : 1 ≤ t)
    (hM : 2 * t * (2 * bitWidth N - 1) ≤ Nat.log 2 M) :
    (∃ red : DTReduction (pigeonRel t M N (by omega)) (ramseyRel M (Nat.log 2 M / 2)),
      red.IsDepthBounded (max 2 (Nat.log 2 M / 2) * bitWidth N)) ∧
    (∃ red : DTReduction (pigeonRel t M N (by omega)) (biRamseyRel M (Nat.log 2 M / 2)),
      red.IsDepthBounded (2 * max 1 (Nat.log 2 M / 2) * bitWidth N)) := by
  have hN : 0 < N := by omega
  let K := 2 * bitWidth N
  have hK3 : 3 ≤ K := by
    have hbw : 2 ≤ bitWidth N := by
      rw [bitWidth_eq_max]
      have h1 : 2 ≤ Nat.clog 2 N := by
        have hlt : 2 ^ 1 < N := by omega
        have := (Nat.lt_clog_iff_pow_lt (by omega : 1 < 2)).mpr hlt
        omega
      exact le_max_of_le_right h1
    omega
  have hsq : N ^ 2 ≤ 2 ^ K := by
    calc N ^ 2 ≤ (2 ^ bitWidth N) ^ 2 := Nat.pow_le_pow_left (le_two_pow_bitWidth N) 2
      _ = 2 ^ (bitWidth N * 2) := (pow_mul 2 _ 2).symm
      _ = 2 ^ K := by rw [Nat.mul_comm]
  have hK' : t * (K - 1) ≤ Nat.log 2 M / 2 := by
    have hmul : 2 * (t * (K - 1)) = 2 * t * (2 * bitWidth N - 1) := by dsimp [K]; ring
    omega
  constructor
  · have hlt : Fintype.card (Fin N) < SimpleGraph.ramseyNumber K K := by
      rw [Fintype.card_fin]
      exact SimpleGraph.lt_ramseyNumber_of_sq_le hK3 hsq
    obtain ⟨G₀, hclq, hind⟩ := SimpleGraph.card_lt_ramseyNumber_iff.mp hlt
    exact ⟨pigeonToRamseyRed hN ht G₀ ⟨hclq, hind⟩ hK',
      isDepthBounded_pigeonToRamseyRed hN ht G₀ ⟨hclq, hind⟩ hK'⟩
  · obtain ⟨E₀, hE₀⟩ := exists_isKBiRamsey_of_sq_le (by omega) hsq
    exact ⟨pigeonToBiRamseyRed hN ht E₀ hE₀ hK',
      isDepthBounded_pigeonToBiRamseyRed hN ht E₀ hE₀ hK'⟩

/-! ### `Ramsey^{dt}, BiRamsey^{dt} ∉ SAP^{dt}` and Refutation of Conjecture `conj:ramsey-ppp` -/

/-- Auxiliary: `n-Pigeon` with `M(n) = 2 ^ (4 * n ^ 2)` and `N(n) = 2 ^ n` (for `n ≥ 2`, padded
at `n < 2`) is `PolyLogRed`-reducible to both `ramseyFamily` and `biRamseyFamily`, yet is NOT
in `SAPdt`. -/
private def widePigeonFamily : SearchFamily :=
  genPigeonFamily
    (fun n => max 2 n)
    (fun n => 2 ^ (4 * (max 2 n) ^ 2))
    (fun n => 2 ^ (max 2 n))
    (fun n => by omega)
    (fun n => Nat.two_pow_pos _)
    (fun n => by
      let m := max 2 n
      have hm : 2 ≤ m := le_max_left 2 n
      have h1 : m - 1 < 2 ^ m := lt_of_le_of_lt (Nat.sub_le m 1) Nat.lt_two_pow_self
      have h2 : (m - 1) * 2 ^ m < 2 ^ m * 2 ^ m :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos m)
      have h3 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← pow_add, show m + m = 2 * m by ring]
      have h4 : 2 * m ≤ 4 * m ^ 2 := by nlinarith
      exact lt_of_lt_of_le (h3 ▸ h2) (Nat.pow_le_pow_right (by omega) h4))

private theorem widePigeonFamily_polyLogRed_ramsey :
    PolyLogRed widePigeonFamily ramseyFamily ∧ PolyLogRed widePigeonFamily biRamseyFamily := by
  have hstep : ∀ n : ℕ,
      let m := max 2 n
      let k := 4 * m ^ 2
      (∃ red : DTReduction (widePigeonFamily.rel n) (ramseyFamily.rel k),
        red.IsDepthBounded (max 2 (k / 2) * bitWidth (2 ^ m))) ∧
      (∃ red : DTReduction (widePigeonFamily.rel n) (biRamseyFamily.rel k),
        red.IsDepthBounded (2 * max 1 (k / 2) * bitWidth (2 ^ m))) := by
    intro n
    dsimp only [widePigeonFamily, ramseyFamily, biRamseyFamily]
    simp only [genPigeonFamily_inputLen, genPigeonFamily_rel]
    set m := max 2 n
    set k := 4 * m ^ 2
    have hm : 2 ≤ m := le_max_left 2 n
    have hN4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have hlogM : Nat.log 2 (2 ^ k) = k := Nat.log_pow (by omega) k
    have hbw : bitWidth (2 ^ m) = m := by rw [bitWidth_two_pow]; omega
    have hMcond : 2 * m * (2 * bitWidth (2 ^ m) - 1) ≤ Nat.log 2 (2 ^ k) := by
      rw [hlogM, hbw]
      calc 2 * m * (2 * m - 1) ≤ 2 * m * (2 * m) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = k := by dsimp [k]; ring
    have hres := exists_pigeonToRamsey_of_erdos (M := 2 ^ k) (N := 2 ^ m) (t := m) hN4 (by omega)
      hMcond
    rw [hlogM] at hres
    exact hres
  -- Bound target `logSize` and reduction depth by polynomials in `logSize
  -- (widePigeonFamily.inputLen n)`.
  have hlog_ge : ∀ n : ℕ, 4 * (max 2 n) ^ 2 ≤ logSize (widePigeonFamily.inputLen n) := by
    intro n
    dsimp only [widePigeonFamily]
    rw [genPigeonFamily_inputLen, logSize_eq_clog]
    have h1 : 2 ^ (4 * (max 2 n) ^ 2) ≤ 2 ^ (4 * (max 2 n) ^ 2) * bitWidth (2 ^ (max 2 n)) + 2 :=
      (Nat.le_mul_of_pos_right _ (one_le_bitWidth _)).trans (Nat.le_add_right _ _)
    exact (Nat.clog_pow 2 _ (by omega)).symm.le.trans (Nat.clog_mono_right 2 h1)
  have htarget_log : ∀ n : ℕ,
      logSize (2 ^ (4 * (max 2 n) ^ 2) * 2 ^ (4 * (max 2 n) ^ 2)) ≤
        2 * logSize (widePigeonFamily.inputLen n) + 2 := by
    intro n
    set k := 4 * (max 2 n) ^ 2
    have hmul : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by ring]
    rw [hmul]
    have h1 := logSize_two_pow_le (2 * k)
    have h2 := hlog_ge n
    omega
  constructor
  · refine ⟨10, 2, fun n => ?_⟩
    set m := max 2 n
    set k := 4 * m ^ 2
    obtain ⟨red, hred⟩ := (hstep n).1
    refine ⟨k, ?_, red, ?_⟩
    · have hL := htarget_log n
      have hL1 := one_le_logSize (widePigeonFamily.inputLen n)
      have hsq : logSize (widePigeonFamily.inputLen n) ≤
          (logSize (widePigeonFamily.inputLen n)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      dsimp only [ramseyFamily]; nlinarith
    · have hbw : bitWidth (2 ^ m) = m := by rw [bitWidth_two_pow]; omega
      have hLge := hlog_ge n
      have hL1 := one_le_logSize (widePigeonFamily.inputLen n)
      have hbound : max 2 (k / 2) * bitWidth (2 ^ m) ≤
          10 * (logSize (widePigeonFamily.inputLen n)) ^ 2 + 10 := by
        rw [hbw]
        have hm_le : m ≤ k := by dsimp [k]; nlinarith [le_max_left 2 n]
        have h1 : max 2 (k / 2) ≤ k :=
          max_le (by have hm : 2 ≤ m := le_max_left 2 n; dsimp [k]; nlinarith)
            (Nat.div_le_self k 2)
        have h2 : max 2 (k / 2) * m ≤ k * k := Nat.mul_le_mul h1 hm_le
        have h3 : k * k ≤ (logSize (widePigeonFamily.inputLen n)) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hLge hLge
        omega
      exact ⟨fun j => (hred.1 j).trans hbound, fun o => (hred.2 o).trans hbound⟩
  · refine ⟨10, 2, fun n => ?_⟩
    set m := max 2 n
    set k := 4 * m ^ 2
    obtain ⟨red, hred⟩ := (hstep n).2
    refine ⟨k, ?_, red, ?_⟩
    · have hL := htarget_log n
      have hL1 := one_le_logSize (widePigeonFamily.inputLen n)
      have hsq : logSize (widePigeonFamily.inputLen n) ≤
          (logSize (widePigeonFamily.inputLen n)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      dsimp only [biRamseyFamily]; nlinarith
    · have hbw : bitWidth (2 ^ m) = m := by rw [bitWidth_two_pow]; omega
      have hLge := hlog_ge n
      have hL1 := one_le_logSize (widePigeonFamily.inputLen n)
      have hbound : 2 * max 1 (k / 2) * bitWidth (2 ^ m) ≤
          10 * (logSize (widePigeonFamily.inputLen n)) ^ 2 + 10 := by
        rw [hbw]
        have hm_le : m ≤ k := by dsimp [k]; nlinarith [le_max_left 2 n]
        have h1 : 2 * max 1 (k / 2) ≤ 2 * k := by dsimp [k]; have := le_max_left 2 n; omega
        have h2 : 2 * max 1 (k / 2) * m ≤ (2 * k) * k := Nat.mul_le_mul h1 hm_le
        have h3 : k * k ≤ (logSize (widePigeonFamily.inputLen n)) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hLge hLge
        nlinarith
      exact ⟨fun j => (hred.1 j).trans hbound, fun o => (hred.2 o).trans hbound⟩

/-- `widePigeonFamily` is not in `SAPdt` (by `no_dtReduction_pigeon_of_lt`). -/
private theorem widePigeonFamily_not_mem_SAPdt : widePigeonFamily ∉ SAPdt := by
  rintro ⟨t, ht, hsub, K, c, hKc⟩
  -- For `n ≥ 2`, `logSize (widePigeonFamily.inputLen n) ≤ 4 * n ^ 2 + n + 4 ≤ 10 * n ^ 2`.
  have hlog_le : ∀ n ≥ 2, logSize (widePigeonFamily.inputLen n) ≤ 10 * n ^ 2 := by
    intro n hn
    dsimp only [widePigeonFamily]
    rw [genPigeonFamily_inputLen]
    have hmax : max 2 n = n := max_eq_right hn
    rw [hmax, bitWidth_two_pow]
    have hmax1 : max 1 n = n := max_eq_right (by omega)
    rw [hmax1]
    have h1 := logSize_mul_le (2 ^ (4 * n ^ 2)) n
    have h2 := logSize_two_pow_le (4 * n ^ 2)
    have h3 : logSize n ≤ n + 2 := by
      rw [logSize_eq_clog]
      have : n + 2 ≤ 2 ^ (n + 2) := Nat.lt_two_pow_self.le
      exact (Nat.clog_mono_right 2 this).trans (Nat.clog_pow 2 (n + 2) (by omega)).le
    nlinarith
  -- So target parameter `m(n)` and depth `d_bin(n)` are bounded by `P * n ^ (2 * c) + P`.
  let P : ℕ := K * 10 ^ c + K + 1
  let e : ℕ := 2 * c
  have hmd : ∀ n ≥ 2,
      K * (logSize (widePigeonFamily.inputLen n)) ^ c + K ≤ P * n ^ e := by
    intro n hn
    have hL := hlog_le n hn
    have hpow : (logSize (widePigeonFamily.inputLen n)) ^ c ≤ 10 ^ c * n ^ e := by
      calc (logSize (widePigeonFamily.inputLen n)) ^ c
          ≤ (10 * n ^ 2) ^ c := Nat.pow_le_pow_left hL c
        _ = 10 ^ c * (n ^ 2) ^ c := Nat.mul_pow 10 (n ^ 2) c
        _ = 10 ^ c * n ^ e := by rw [← pow_mul]
    have hne : 1 ≤ n ^ e := one_le_pow₀ (by omega)
    dsimp only [P]
    nlinarith
  -- Since `t` is subpolynomial, choose `n₁` such that for all `m ≥ n₁`, `(t m) ^ (e + 1) ≤ m`.
  obtain ⟨n₁, hn₁⟩ := hsub (e + 1) (by omega)
  -- Let `T₀` be the maximum of `t m` for `m < n₁`.
  let T₀ : ℕ := ((Finset.range n₁).image t).sup id
  have hT₀ : ∀ m < n₁, t m ≤ T₀ := fun m hm =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem t (Finset.mem_range.mpr hm))
  -- Also `t m ≤ m + T₀` for ALL `m : ℕ` (since for `m ≥ n₁`, `t m ≤ (t m)^(e+1) ≤ m`).
  have ht_lin : ∀ m : ℕ, t m ≤ m + T₀ := by
    intro m
    by_cases hm : m < n₁
    · have := hT₀ m hm; omega
    · have h1 := hn₁ m (by omega)
      have h2 : t m ≤ (t m) ^ (e + 1) := le_self_pow₀ (by have := ht m; omega) (by omega)
      omega
  -- Bound `(t m - 1) * (max 1 d_bin * bitWidth (2 ^ m))^2` by a polynomial in `n`, then beat it
  -- with `2 ^ n / 2`!
  let Q : ℕ := (P + T₀ + 1) * (P + 2) ^ 4
  let q : ℕ := 5 * e
  obtain ⟨n₂, hn₂⟩ := exists_poly_le_two_pow_div_two Q q
  let n := max (max n₂ (T₀ + 2)) (max (P + 2) 2)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hnT0 : T₀ + 2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnP : P + 2 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnn2 : n₂ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨m, hmlen, red, hred⟩ := hKc n
  have hm_le : m ≤ P * n ^ e :=
    (le_logSize_tightPigeon ht m).trans (hmlen.trans (hmd n hn2))
  let d_bin := K * (logSize (widePigeonFamily.inputLen n)) ^ c + K
  have hd_le : d_bin ≤ P * n ^ e := hmd n hn2
  -- First prove `t m < n`!
  have htm_lt : t m < n := by
    by_cases hlt : m < n₁
    · have := hT₀ m hlt; omega
    · have hpow_le : (t m) ^ (e + 1) ≤ m := hn₁ m (by omega)
      have hlt_n : P * n ^ e < n ^ (e + 1) := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      have hlt_pow : (t m) ^ (e + 1) < n ^ (e + 1) := lt_of_le_of_lt (hpow_le.trans hm_le) hlt_n
      by_contra hge
      push Not at hge
      exact absurd hlt_pow (not_lt.mpr (Nat.pow_le_pow_left hge (e + 1)))
  -- Next prove `(t m - 1) * (max 1 d_bin * bitWidth (2 ^ m)) ^ 2 ≤ 2 ^ n / 2`!
  have hne1 : 1 ≤ n ^ e := one_le_pow₀ (by omega)
  have htm_poly : t m - 1 ≤ (P + T₀ + 1) * n ^ e := by
    calc t m - 1 ≤ t m := Nat.sub_le _ _
      _ ≤ m + T₀ := ht_lin m
      _ ≤ P * n ^ e + T₀ * n ^ e := Nat.add_le_add hm_le (Nat.le_mul_of_pos_right T₀ hne1)
      _ = (P + T₀) * n ^ e := by ring
      _ ≤ (P + T₀ + 1) * n ^ e := Nat.mul_le_mul_right _ (by omega)
  have hd_max : max 1 d_bin ≤ (P + 1) * n ^ e :=
    max_le (hne1.trans (Nat.le_mul_of_pos_left _ (by omega)))
      (hd_le.trans (Nat.mul_le_mul_right _ (by omega)))
  have hbw : bitWidth (2 ^ m) ≤ (P + 1) * n ^ e := by
    rw [bitWidth_two_pow]
    exact max_le (hne1.trans (Nat.le_mul_of_pos_left _ (by omega)))
      (hm_le.trans (Nat.mul_le_mul_right _ (by omega)))
  have hprod : max 1 d_bin * bitWidth (2 ^ m) ≤ (P + 1) ^ 2 * n ^ (2 * e) := by
    calc max 1 d_bin * bitWidth (2 ^ m)
        ≤ ((P + 1) * n ^ e) * ((P + 1) * n ^ e) := Nat.mul_le_mul hd_max hbw
      _ = (P + 1) ^ 2 * (n ^ e * n ^ e) := by ring
      _ = (P + 1) ^ 2 * n ^ (2 * e) := by rw [← pow_add, show e + e = 2 * e by ring]
  have hsq : (max 1 d_bin * bitWidth (2 ^ m)) ^ 2 ≤ (P + 1) ^ 4 * n ^ (4 * e) := by
    calc (max 1 d_bin * bitWidth (2 ^ m)) ^ 2
        ≤ ((P + 1) ^ 2 * n ^ (2 * e)) ^ 2 := Nat.pow_le_pow_left hprod 2
      _ = (P + 1) ^ 4 * n ^ (4 * e) := by rw [Nat.mul_pow, ← pow_mul, ← pow_mul]; ring
  have hbound : (t m - 1) * (max 1 d_bin * bitWidth (2 ^ m)) ^ 2 ≤ 2 ^ n / 2 := by
    have h1 : (P + 1) ^ 4 ≤ (P + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    calc (t m - 1) * (max 1 d_bin * bitWidth (2 ^ m)) ^ 2
        ≤ ((P + T₀ + 1) * n ^ e) * ((P + 1) ^ 4 * n ^ (4 * e)) := Nat.mul_le_mul htm_poly hsq
      _ = ((P + T₀ + 1) * (P + 1) ^ 4) * (n ^ e * n ^ (4 * e)) := by ring
      _ = ((P + T₀ + 1) * (P + 1) ^ 4) * n ^ q := by
          rw [← pow_add]; dsimp [q]; congr 2; ring
      _ ≤ Q * n ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      _ ≤ Q * n ^ q + Q := Nat.le_add_right _ _
      _ ≤ 2 ^ n / 2 := hn₂ n hnn2
  have hred' : red.IsDepthBounded (max 1 d_bin) :=
    ⟨fun j => (hred.1 j).trans (le_max_right 1 d_bin),
     fun o => (hred.2 o).trans (le_max_right 1 d_bin)⟩
  have hmax_n : max 2 n = n := max_eq_right hn2
  have hcast : ∀ {k₁ k₂ : ℕ} (_hEq : k₁ = k₂)
      (r : DTReduction (pigeonRel k₁ (2 ^ (4 * k₁ ^ 2)) (2 ^ k₁) (Nat.two_pow_pos k₁))
        (pigeonRel (t m) ((t m - 1) * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m))),
      r.IsDepthBounded (max 1 d_bin) →
      ∃ r' : DTReduction (pigeonRel k₂ (2 ^ (4 * k₂ ^ 2)) (2 ^ k₂) (Nat.two_pow_pos k₂))
        (pigeonRel (t m) ((t m - 1) * 2 ^ m + 1) (2 ^ m) (Nat.two_pow_pos m)),
        r'.IsDepthBounded (max 1 d_bin) := by
    rintro k _ rfl r hr; exact ⟨r, hr⟩
  obtain ⟨redC, hredC⟩ := hcast hmax_n red hred'
  exact no_dtReduction_pigeon_of_lt (ht m) htm_lt (Nat.two_pow_pos n) (Nat.two_pow_pos m)
    (le_max_left 1 d_bin) hbound (Nat.lt_succ_self _) redC hredC

/-- **Corollary `cor:ramsey-ppp`** (`main.tex:862`): `Ramsey^{dt} ∉ SAP^{dt}`. -/
theorem ramseyFamily_not_mem_SAPdt : ramseyFamily ∉ SAPdt := by
  rintro ⟨t, ht, hsub, hmem⟩
  exact widePigeonFamily_not_mem_SAPdt
    ⟨t, ht, hsub, polyLogRed_trans widePigeonFamily_polyLogRed_ramsey.1 hmem⟩

/-- **Corollary `cor:ramsey-ppp`** (`main.tex:862`, bipartite): `BiRamsey^{dt} ∉ SAP^{dt}`. -/
theorem biRamseyFamily_not_mem_SAPdt : biRamseyFamily ∉ SAPdt := by
  rintro ⟨t, ht, hsub, hmem⟩
  exact widePigeonFamily_not_mem_SAPdt
    ⟨t, ht, hsub, polyLogRed_trans widePigeonFamily_polyLogRed_ramsey.2 hmem⟩

/-- **Theorem `thm:ramsey-pigeon`** (`main.tex:283`): there is no black-box (`PolyLogRed`)
reduction from `Ramsey` to `Pigeon`, refuting `GoldbergPapadimitriouConjecture` in the black-box
setting. -/
theorem ramseyFamily_not_mem_PPPdt : ¬ GoldbergPapadimitriouConjecture := by
  intro hppp
  apply ramseyFamily_not_mem_SAPdt
  refine ⟨fun _ => 2, fun _ => le_rfl, fun k hk => ⟨2 ^ k, fun n hn => hn⟩, hppp⟩

/-! ### `((n - log n) / 2)-BiRamsey ∈ PAP^{dt}` (Lemma `lem:biramsey-pap`, `main.tex:887`) -/

/-- The weakened bipartite Ramsey family `((n - log n)/2)-BiRamsey` on `(2^n, 2^n)` vertices. -/
def biRamseyWeakFamily : SearchFamily where
  inputLen n := 2 ^ n * 2 ^ n
  Out n := Finset (Fin (2 ^ n)) × Finset (Fin (2 ^ n))
  rel n := biRamseyRel (2 ^ n) ((n - Nat.clog 2 (max 1 n)) / 2)
  total n := isTotal_biRamseyRel (by
    have hle : (n - Nat.clog 2 (max 1 n)) / 2 ≤ n / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    calc biRamseyNumber ((n - Nat.clog 2 (max 1 n)) / 2) ((n - Nat.clog 2 (max 1 n)) / 2)
        ≤ 4 ^ ((n - Nat.clog 2 (max 1 n)) / 2) := biRamseyNumber_le_four_pow _
      _ ≤ 4 ^ (n / 2) := Nat.pow_le_pow_right (by omega) hle
      _ = 2 ^ (2 * (n / 2)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega))

/-- Little-endian binary decoding `decodeNat` is injective on `Fin k → Bool`. -/
private theorem decodeNat_injective {k : ℕ} {bs₁ bs₂ : Fin k → Bool}
    (h : decodeNat bs₁ = decodeNat bs₂) : bs₁ = bs₂ := by
  induction k with
  | zero => funext b; exact Fin.elim0 b
  | succ k ih =>
    rw [decodeNat_eq_sum, decodeNat_eq_sum] at h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have hlt1 : decodeNat (fun b : Fin k => bs₁ b.castSucc) < 2 ^ k := decodeNat_lt_two_pow _
    have hlt2 : decodeNat (fun b : Fin k => bs₂ b.castSucc) < 2 ^ k := decodeNat_lt_two_pow _
    rw [decodeNat_eq_sum] at hlt1 hlt2
    have hlast : bs₁ (Fin.last k) = bs₂ (Fin.last k) := by
      cases h1 : bs₁ (Fin.last k) <;> cases h2 : bs₂ (Fin.last k)
      · rfl
      · simp [h1, h2] at h; omega
      · simp [h1, h2] at h; omega
      · rfl
    have hrest : decodeNat (fun b : Fin k => bs₁ b.castSucc) =
        decodeNat (fun b : Fin k => bs₂ b.castSucc) := by
      rw [decodeNat_eq_sum, decodeNat_eq_sum]; rw [hlast] at h; omega
    have hprev := ih hrest
    funext b
    refine Fin.lastCases hlast (fun i => congrFun hprev i) b

/-- **Lemma `lem:biramsey-pap`** (`main.tex:887`): `((n - log n)/2)-BiRamsey ∈ PAP^{dt}`. -/
theorem biRamseyWeakFamily_mem_PAPdt : biRamseyWeakFamily ∈ PAPdt := by
  classical
  refine ⟨20, 2, fun n => ?_⟩
  refine ⟨n, ?_, ?_⟩
  · have hL_ge : n ≤ logSize (biRamseyWeakFamily.inputLen n) := by
      dsimp only [biRamseyWeakFamily]
      rw [logSize_eq_clog]
      have h1 : 2 ^ n ≤ 2 ^ n * 2 ^ n + 2 := by
        have := Nat.one_le_two_pow (n := n)
        nlinarith
      exact (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 h1)
    have hL1 := one_le_logSize (biRamseyWeakFamily.inputLen n)
    have hup := logSize_tightPigeon_le (t := fun m => max 2 m) (C := 2) (c := 1)
      (fun m => by simp; omega) n
    have hle : (2 + 2) * (n + 1) ^ (1 + 1) + (2 + 6) ≤
        20 * (logSize (biRamseyWeakFamily.inputLen n)) ^ 2 + 20 := by
      have hsq : (n + 1) ^ 2 ≤ (logSize (biRamseyWeakFamily.inputLen n) + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have heq : (2 + 2) * (n + 1) ^ (1 + 1) + (2 + 6) = 4 * (n + 1) ^ 2 + 8 := by ring
      rw [heq]; nlinarith
    exact hup.trans hle
  · by_cases hn2 : n < 2
    · have hK0 : (n - Nat.clog 2 (max 1 n)) / 2 = 0 := by
        interval_cases n <;> simp [Nat.clog]
      refine ⟨{ f := fun _ => .leaf false
                g := fun _ => .leaf (∅, ∅)
                correct := fun _ _ _ => by
                  dsimp only [biRamseyWeakFamily, biRamseyRel]
                  rw [hK0]
                  left
                  exact ⟨Finset.card_empty, Finset.card_empty, fun _ h => nomatch h⟩ }, ?_⟩
      exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
    push Not at hn2
    have hmax2 : max 2 n = n := max_eq_right hn2
    have hmax1 : max 1 n = n := max_eq_right (by omega)
    let L := n - Nat.clog 2 n
    let K := L / 2
    have hL_le : L ≤ n := Nat.sub_le _ _
    have hL_pos : 1 ≤ L := by
      have hclog_lt : Nat.clog 2 n < n := by
        by_cases hn3 : n = 2
        · subst hn3; decide
        · have hn3' : 3 ≤ n := by omega
          have hpow : n ≤ 2 ^ (n - 1) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn3'
            induction m with
            | zero => norm_num
            | succ m ihm =>
              have h1 : 2 ^ (3 + (m + 1) - 1) = 2 * 2 ^ (3 + m - 1) := by
                rw [show 3 + (m + 1) - 1 = (3 + m - 1) + 1 by omega, pow_succ']
              omega
          have hle := (Nat.clog_mono_right 2 hpow).trans (Nat.clog_pow 2 (n - 1) (by omega)).le
          omega
      omega
    have hbwL : bitWidth (2 ^ L) = L := by rw [bitWidth_two_pow]; omega
    have hM_le : (n - 1) * 2 ^ L + 1 ≤ 2 ^ n := by
      have hclog_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
      have hclog_lt_n : Nat.clog 2 n ≤ n := by omega
      have hpow : 2 ^ n = 2 ^ Nat.clog 2 n * 2 ^ L := by
        rw [← pow_add, Nat.add_sub_of_le hclog_lt_n]
      have hpos : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      calc (n - 1) * 2 ^ L + 1 ≤ (n - 1) * 2 ^ L + 2 ^ L := by omega
        _ = (n - 1 + 1) * 2 ^ L := by ring
        _ = n * 2 ^ L := by rw [Nat.sub_add_cancel (by omega)]
        _ ≤ 2 ^ Nat.clog 2 n * 2 ^ L := Nat.mul_le_mul_right _ hclog_le
        _ = 2 ^ n := hpow.symm
    have hL_lt_2n : L ≤ 2 ^ n := hL_le.trans Nat.lt_two_pow_self.le
    let red1 : DTReduction (biRamseyRel (2 ^ n) K)
        (pigeonRel n ((n - 1) * 2 ^ L + 1) (2 ^ L) (Nat.two_pow_pos L)) :=
      { f := fun idx =>
          let pair := finProdFinEquiv.symm idx
          let y : Fin ((n - 1) * 2 ^ L + 1) := pair.1
          let b : Fin (bitWidth (2 ^ L)) := pair.2
          .node (finProdFinEquiv (⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩,
            ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩)) (.leaf false) (.leaf true)
        g := fun S =>
          if hS : S.card = n then
            have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            let y₀ : Fin ((n - 1) * 2 ^ L + 1) := hSne.choose
            let ys : Finset (Fin (2 ^ n)) :=
              (takeFinset K S).image fun y => ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩
            dtQueryList (fun x =>
              let xsTrue : Finset (Fin (2 ^ n)) :=
                ((Finset.range L).attach.filter fun ⟨i, hi⟩ =>
                  adjMatrix x ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
                    ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ = true).image
                  fun ⟨i, hi⟩ => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
              let xsFalse : Finset (Fin (2 ^ n)) :=
                ((Finset.range L).attach.filter fun ⟨i, hi⟩ =>
                  adjMatrix x ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
                    ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ = false).image
                  fun ⟨i, hi⟩ => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
              if K ≤ xsTrue.card then (takeFinset K xsTrue, ys) else (takeFinset K xsFalse, ys))
              ((List.finRange L).map fun i =>
                finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hL_lt_2n⟩,
                  ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩))
              (fun _ => false)
          else .leaf (∅, ∅)
        correct := fun x S hS => by
          obtain ⟨hScard, hole, hhole⟩ := hS
          have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          let y₀ := hSne.choose
          have hy₀S : y₀ ∈ S := hSne.choose_spec
          have hcol_eq : ∀ y ∈ S, ∀ (i : ℕ) (hi : i < L),
              adjMatrix x ⟨i, lt_of_lt_of_le hi hL_lt_2n⟩ ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩ =
              adjMatrix x ⟨i, lt_of_lt_of_le hi hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ := by
            intro y hy i hi
            have hy_hole := hhole y hy
            have hy₀_hole := hhole y₀ hy₀S
            have hdec_eq :
                decodeFin (2 ^ L) (Nat.two_pow_pos L) (fun b : Fin (bitWidth (2 ^ L)) =>
                  adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                    ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩) =
                decodeFin (2 ^ L) (Nat.two_pow_pos L) (fun b : Fin (bitWidth (2 ^ L)) =>
                  adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                    ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩) := by
              have h1 : decodeMap (Nat.two_pow_pos L) (fun idx =>
                  (DecisionTree.node (finProdFinEquiv
                    (⟨(finProdFinEquiv.symm idx).2.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩,
                     ⟨(finProdFinEquiv.symm idx).1.val,
                       lt_of_lt_of_le (finProdFinEquiv.symm idx).1.isLt hM_le⟩))
                    (.leaf false) (.leaf true)).eval x) y =
                  decodeFin (2 ^ L) (Nat.two_pow_pos L) (fun b : Fin (bitWidth (2 ^ L)) =>
                    adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                      ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩) := by
                rw [decodeMap_apply]; unfold adjMatrix
                congr 1; funext b
                simp only [Equiv.symm_apply_apply, DecisionTree.eval_node]
                cases x (finProdFinEquiv (⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩,
                  ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩)) <;> rfl
              have h2 : decodeMap (Nat.two_pow_pos L) (fun idx =>
                  (DecisionTree.node (finProdFinEquiv
                    (⟨(finProdFinEquiv.symm idx).2.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩,
                     ⟨(finProdFinEquiv.symm idx).1.val,
                       lt_of_lt_of_le (finProdFinEquiv.symm idx).1.isLt hM_le⟩))
                    (.leaf false) (.leaf true)).eval x) y₀ =
                  decodeFin (2 ^ L) (Nat.two_pow_pos L) (fun b : Fin (bitWidth (2 ^ L)) =>
                    adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                      ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩) := by
                rw [decodeMap_apply]; unfold adjMatrix
                congr 1; funext b
                simp only [Equiv.symm_apply_apply, DecisionTree.eval_node]
                cases x (finProdFinEquiv (⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩,
                  ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩)) <;> rfl
              rw [← h1, ← h2, hy_hole, hy₀_hole]
            have hlt1 : decodeNat (fun b : Fin (bitWidth (2 ^ L)) =>
                adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                  ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩) < 2 ^ L :=
              (decodeNat_lt_two_pow _).trans_eq (by rw [hbwL])
            have hlt2 : decodeNat (fun b : Fin (bitWidth (2 ^ L)) =>
                adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                  ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩) < 2 ^ L :=
              (decodeNat_lt_two_pow _).trans_eq (by rw [hbwL])
            have hnat_eq : decodeNat (fun b : Fin (bitWidth (2 ^ L)) =>
                adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                  ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩) =
                decodeNat (fun b : Fin (bitWidth (2 ^ L)) =>
                  adjMatrix x ⟨b.val, lt_of_lt_of_le (by omega) hL_lt_2n⟩
                    ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩) := by
              rw [decodeFin_eq_dite, decodeFin_eq_dite] at hdec_eq
              simp only [hlt1, hlt2, ↓reduceDIte] at hdec_eq
              exact congrArg Fin.val hdec_eq
            have hfun := decodeNat_injective hnat_eq
            exact congrFun hfun ⟨i, by omega⟩
          -- Now evaluate `g S` on `x` using `eval_dtQueryList`!
          dsimp only
          simp only [hScard, ↓reduceDIte]
          rw [eval_dtQueryList]
          let x' : Fin (2 ^ n * 2 ^ n) → Bool := fun j =>
            if j ∈ (List.finRange L).map fun i =>
              finProdFinEquiv (⟨i.val, lt_of_lt_of_le i.isLt hL_lt_2n⟩,
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩)
            then x j else false
          have hx'_eq : ∀ (i : ℕ) (hi : i < L),
              adjMatrix x' ⟨i, lt_of_lt_of_le hi hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ =
              adjMatrix x ⟨i, lt_of_lt_of_le hi hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ := by
            intro i hi
            unfold adjMatrix x'
            have hmem : finProdFinEquiv (⟨i, lt_of_lt_of_le hi hL_lt_2n⟩,
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩) ∈
                (List.finRange L).map fun i' : Fin L =>
                  finProdFinEquiv (⟨i'.val, lt_of_lt_of_le i'.isLt hL_lt_2n⟩,
                    ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩) :=
              List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
            simp [hmem]
          let ys : Finset (Fin (2 ^ n)) :=
            (takeFinset K S).image fun y => ⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩
          have hys_card : ys.card = K := by
            dsimp only [ys]
            rw [Finset.card_image_of_injective (takeFinset K S)
              (f := fun y : Fin ((n - 1) * 2 ^ L + 1) =>
                (⟨y.val, lt_of_lt_of_le y.isLt hM_le⟩ : Fin (2 ^ n)))
              (fun a b heq => Fin.ext (congrArg (Fin.val (n := 2 ^ n)) heq))]
            exact card_takeFinset (by omega)
          let xsTrue : Finset (Fin (2 ^ n)) :=
            ((Finset.range L).attach.filter fun ⟨i, hi⟩ =>
              adjMatrix x' ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ = true).image
              fun ⟨i, hi⟩ => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
          let xsFalse : Finset (Fin (2 ^ n)) :=
            ((Finset.range L).attach.filter fun ⟨i, hi⟩ =>
              adjMatrix x' ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ = false).image
              fun ⟨i, hi⟩ => ⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hL_lt_2n⟩
          have hinj_emb : Function.Injective
              (fun p : {i // i ∈ Finset.range L} =>
                (⟨p.1, lt_of_lt_of_le (Finset.mem_range.mp p.2) hL_lt_2n⟩ : Fin (2 ^ n))) := by
            intro a b heq; ext; exact congrArg Fin.val heq
          have hsum_tf : xsTrue.card + xsFalse.card = L := by
            rw [Finset.card_image_of_injective _ hinj_emb,
              Finset.card_image_of_injective _ hinj_emb]
            let sT := (Finset.range L).attach.filter fun p : {i // i ∈ Finset.range L} =>
              adjMatrix x' ⟨p.1, lt_of_lt_of_le (Finset.mem_range.mp p.2) hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ = true
            let sF := (Finset.range L).attach.filter fun p : {i // i ∈ Finset.range L} =>
              adjMatrix x' ⟨p.1, lt_of_lt_of_le (Finset.mem_range.mp p.2) hL_lt_2n⟩
                ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩ = false
            have hdisj : Disjoint sT sF := by
              rw [Finset.disjoint_left]
              intro p h1 h2
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              rw [e1] at e2; cases e2
            have hunion : sT ∪ sF = (Finset.range L).attach := by
              ext p
              simp only [sT, sF, Finset.mem_union, Finset.mem_filter]
              constructor
              · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
              · intro h
                cases hval : adjMatrix x' ⟨p.1, lt_of_lt_of_le (Finset.mem_range.mp p.2) hL_lt_2n⟩
                    ⟨y₀.val, lt_of_lt_of_le y₀.isLt hM_le⟩
                · exact Or.inr ⟨h, rfl⟩
                · exact Or.inl ⟨h, rfl⟩
            change sT.card + sF.card = L
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_attach,
              Finset.card_range]
          dsimp only [biRamseyRel]
          change (if K ≤ xsTrue.card then (takeFinset K xsTrue, ys) else (takeFinset K xsFalse, ys))
            |> fun UV => IsBiClique (adjMatrix x) K UV.1 UV.2 ∨
              IsBiIndepSet (adjMatrix x) K UV.1 UV.2
          split_ifs with hT
          · left
            refine ⟨card_takeFinset hT, hys_card, fun u hu v hv => ?_⟩
            have huT : u ∈ xsTrue := takeFinset_subset K xsTrue hu
            obtain ⟨⟨i, hi⟩, hfilt, rfl⟩ := Finset.mem_image.mp huT
            have hiL : i < L := Finset.mem_range.mp hi
            have hval := (Finset.mem_filter.mp hfilt).2
            dsimp only at hval ⊢
            rw [hx'_eq i hiL] at hval
            obtain ⟨y, hyTake, rfl⟩ := Finset.mem_image.mp hv
            have hyS : y ∈ S := takeFinset_subset K S hyTake
            rw [hcol_eq y hyS i hiL, hval]
          · right
            have hF : K ≤ xsFalse.card := by omega
            refine ⟨card_takeFinset hF, hys_card, fun u hu v hv => ?_⟩
            have huF : u ∈ xsFalse := takeFinset_subset K xsFalse hu
            obtain ⟨⟨i, hi⟩, hfilt, rfl⟩ := Finset.mem_image.mp huF
            have hiL : i < L := Finset.mem_range.mp hi
            have hval := (Finset.mem_filter.mp hfilt).2
            dsimp only at hval ⊢
            rw [hx'_eq i hiL] at hval
            obtain ⟨y, hyTake, rfl⟩ := Finset.mem_image.mp hv
            have hyS : y ∈ S := takeFinset_subset K S hyTake
            rw [hcol_eq y hyS i hiL, hval] }
    have hred1_depth : red1.IsDepthBounded L := by
      refine ⟨fun idx => ?_, fun S => ?_⟩
      · dsimp only [red1]
        exact hL_pos
      · dsimp only [red1]
        split_ifs
        · rw [depth_dtQueryList, List.length_map, List.length_finRange]
        · simp
    let red2 := pigeonTightCopyReduction (t := n) hn2 hL_le
    have hred2_depth : red2.IsDepthBounded 1 := isDepthBounded_pigeonTightCopyReduction hn2 hL_le
    let red := red1.comp red2
    have hred_depth := DTReduction.isDepthBounded_comp hred1_depth hred2_depth
    have hL_ge : n ≤ logSize (biRamseyWeakFamily.inputLen n) := by
      dsimp only [biRamseyWeakFamily]; rw [logSize_eq_clog]
      have h1 : 2 ^ n ≤ 2 ^ n * 2 ^ n + 2 := by have := Nat.one_le_two_pow (n := n); nlinarith
      exact (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 h1)
    have hbound : L * (1 + 1) ≤ 20 * (logSize (biRamseyWeakFamily.inputLen n)) ^ 2 + 20 := by
      have hsq : logSize (biRamseyWeakFamily.inputLen n) ≤
          (logSize (biRamseyWeakFamily.inputLen n)) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      nlinarith
    have hKeq : K = (n - Nat.clog 2 (max 1 n)) / 2 := by
      dsimp only [K, L]; rw [hmax1]
    have hcast : ∀ {K₁ K₂ k₁ k₂ : ℕ} (_hK : K₁ = K₂) (_hk : k₁ = k₂)
        (r : DTReduction (biRamseyRel (2 ^ n) K₁)
          (pigeonRel k₁ ((k₁ - 1) * 2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n))),
        r.IsDepthBounded (L * (1 + 1)) →
        ∃ r' : DTReduction (biRamseyRel (2 ^ n) K₂)
          (pigeonRel k₂ ((k₂ - 1) * 2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n)),
          r'.IsDepthBounded (L * (1 + 1)) := by
      rintro K' _ k' _ rfl rfl r hr; exact ⟨r, hr⟩
    obtain ⟨redC, hredC⟩ := hcast hKeq hmax2.symm red hred_depth
    exact ⟨redC, ⟨fun j => (hredC.1 j).trans hbound, fun o => (hredC.2 o).trans hbound⟩⟩

end Papers.arxiv_2401_12604
