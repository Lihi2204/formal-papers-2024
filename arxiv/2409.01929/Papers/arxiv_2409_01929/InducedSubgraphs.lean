module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyễn Duy Tân,
   "On the gcd-graphs over polynomial rings", arXiv:2409.01929,
   https://arxiv.org/abs/2409.01929, DOI: https://doi.org/10.4153/s0008414x25101673. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2409_01929.Defs

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.Irreducible

/-!
# Induced Subgraphs of gcd-Graphs over Polynomial Rings

This module formalizes induced subgraph universality results for gcd-graphs over finite-field
polynomial rings, under standard Lean axioms:

* Extending an induced subgraph embedding by a tensor-product factor of a complete graph.
* The Erdős–Evans theorem: every finite simple graph is an induced subgraph of the unitary
  Cayley graph on `ZMod n` for some squarefree `n ≥ 1`.
* Existence of monic irreducible polynomials of every positive degree over a finite field
  (`exists_monic_irreducible_natDegree`).
* Function-field Erdős–Evans universality: every finite simple graph embeds as an induced
  subgraph of `gcdGraph F {1}` for monic `F` with every sufficiently large `polyOmega F`.
* Every finite simple graph embeds as an induced subgraph of `gcdGraph f D` for some monic `f`
  and divisor set `D` of any prescribed positive cardinality `k`.
* A clique-number upper bound when a common multiple `g ∣ f` of `D` does not lie in `D`.
* Universality for any fixed nonempty finite set `D` of monic polynomials after passing to a
  finite field extension `L / K`.
-/

public section

namespace Papers.arxiv_2409_01929

open Polynomial

section TensorComplete

/-- If `G` embeds as an induced subgraph of `H`, then `G` embeds as an induced subgraph of
`H.tensorProd (⊤ : SimpleGraph V)`. -/
def embedding_tensorProd_top {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ↪g H) : G ↪g H.tensorProd (⊤ : SimpleGraph V) where
  toFun v := (e v, v)
  inj' _ _ h := (Prod.mk.inj h).2
  map_rel_iff' := by
    intro u v
    change (H.tensorProd (⊤ : SimpleGraph V)).Adj (e u, u) (e v, v) ↔ G.Adj u v
    rw [SimpleGraph.tensorProd_adj]
    simp only [SimpleGraph.top_adj, e.map_rel_iff, ne_eq, and_iff_left_iff_imp]
    exact fun h ↦ G.ne_of_adj h

@[simp]
lemma embedding_tensorProd_top_apply {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G ↪g H) (v : V) :
    embedding_tensorProd_top G H e v = (e v, v) := by
  unfold embedding_tensorProd_top
  rfl

/-- If `G` embeds into `H` and `Fintype.card V ≤ n`, then `G` embeds into
`H.tensorProd (⊤ : SimpleGraph (Fin n))`. -/
noncomputable def embedding_tensorProd_top_fin {V W : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ↪g H) (hn : Fintype.card V ≤ n) :
    G ↪g H.tensorProd (⊤ : SimpleGraph (Fin n)) where
  toFun v := (e v, Fin.castLE hn (Fintype.equivFin V v))
  inj' u v h := by
    have h2 := (Prod.mk.inj h).2
    exact (Fintype.equivFin V).injective (Fin.castLE_injective hn h2)
  map_rel_iff' := by
    intro u v
    change (H.tensorProd (⊤ : SimpleGraph (Fin n))).Adj
      (e u, Fin.castLE hn (Fintype.equivFin V u))
      (e v, Fin.castLE hn (Fintype.equivFin V v)) ↔ G.Adj u v
    rw [SimpleGraph.tensorProd_adj, SimpleGraph.top_adj, e.map_rel_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ G.ne_of_adj h ?_⟩⟩
    exact (Fintype.equivFin V).injective (Fin.castLE_injective hn heq)

end TensorComplete

section ErdosEvans

/-- Coordinatewise product of a nonempty family of simple graphs (iterated tensor product). -/
private def piGraph {ι : Type*} [Nonempty ι] {α : ι → Type*} (G : ∀ i, SimpleGraph (α i)) :
    SimpleGraph (∀ i, α i) where
  Adj x y := ∀ i, (G i).Adj (x i) (y i)
  symm := ⟨fun _ _ h i ↦ (G i).adj_symm (h i)⟩
  loopless := ⟨fun x h ↦
    let ⟨i⟩ := ‹Nonempty ι›
    (G i).loopless.irrefl (x i) (h i)⟩

/-- For a prime `p`, `SimpleGraph.unitaryCayleyGraph p` is isomorphic to the complete graph on
`ZMod p`. -/
private def unitaryCayleyGraph_prime_iso_top {p : ℕ} (hp : p.Prime) :
    SimpleGraph.unitaryCayleyGraph p ≃g (⊤ : SimpleGraph (ZMod p)) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro a b
    have _ : Fact p.Prime := ⟨hp⟩
    change a ≠ b ↔ (SimpleGraph.unitaryCayleyGraph p).Adj a b
    rw [SimpleGraph.unitaryCayleyGraph_adj]
    refine ⟨fun hne ↦ ⟨hne, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)⟩, fun h ↦ h.1⟩

/-- Iterated CRT isomorphism: for pairwise distinct primes `p : Fin (k + 1) → ℕ`,
`unitaryCayleyGraph (∏ i, p i)` is isomorphic to `piGraph` of complete graphs on `ZMod (p i)`. -/
private lemma unitaryCayleyGraph_prod_primes_iso :
    ∀ {k : ℕ} (p : Fin (k + 1) → ℕ),
      (∀ i, (p i).Prime) → Function.Injective p →
      Nonempty (SimpleGraph.unitaryCayleyGraph (∏ i, p i) ≃g
        piGraph (fun i : Fin (k + 1) ↦ (⊤ : SimpleGraph (ZMod (p i)))))
  | 0, p, hprime, _ => by
    rw [Fin.prod_univ_one]
    let e0 : (⊤ : SimpleGraph (ZMod (p 0))) ≃g
        piGraph (fun i : Fin 1 ↦ (⊤ : SimpleGraph (ZMod (p i)))) :=
      { toEquiv :=
          { toFun := fun x i ↦ (Fin.eq_zero i).symm ▸ x
            invFun := fun f ↦ f 0
            left_inv := fun _ ↦ rfl
            right_inv := fun f ↦ by
              ext i
              obtain rfl : i = 0 := Fin.eq_zero i
              rfl }
        map_rel_iff' := by
          intro a b
          change (∀ i : Fin 1, ((Fin.eq_zero i).symm ▸ a) ≠ ((Fin.eq_zero i).symm ▸ b)) ↔ a ≠ b
          constructor
          · intro h
            exact h 0
          · intro h i
            obtain rfl : i = 0 := Fin.eq_zero i
            exact h }
    exact ⟨(unitaryCayleyGraph_prime_iso_top (hprime 0)).trans e0⟩
  | k + 1, p, hprime, hinj => by
    rw [Fin.prod_univ_castSucc]
    let p' : Fin (k + 1) → ℕ := fun i ↦ p i.castSucc
    have hprime' : ∀ i, (p' i).Prime := fun i ↦ hprime i.castSucc
    have hinj' : Function.Injective p' := fun i j h ↦ Fin.castSucc_injective _ (hinj h)
    obtain ⟨ih⟩ := unitaryCayleyGraph_prod_primes_iso p' hprime' hinj'
    have hcop : (∏ i, p' i).Coprime (p (Fin.last (k + 1))) :=
      Nat.Coprime.prod_left fun i _ ↦
        (Nat.coprime_primes (hprime' i) (hprime (Fin.last (k + 1)))).mpr
          (fun h ↦ Fin.castSucc_ne_last i (hinj h))
    have hm2 : 2 ≤ ∏ i : Fin (k + 1), p' i := by
      have h0 : 2 ≤ p' 0 := (hprime' 0).two_le
      have hdvd : p' 0 ∣ ∏ i : Fin (k + 1), p' i :=
        Finset.dvd_prod_of_mem p' (Finset.mem_univ 0)
      have hpos : 0 < ∏ i : Fin (k + 1), p' i :=
        Finset.prod_pos fun i _ ↦ (hprime' i).pos
      exact le_trans h0 (Nat.le_of_dvd hpos hdvd)
    have hn2 : 2 ≤ p (Fin.last (k + 1)) := (hprime (Fin.last (k + 1))).two_le
    let e1 := SimpleGraph.unitaryCayleyGraphMulIso hcop hm2 hn2
    let e2 := SimpleGraph.Iso.tensorProdCongr ih
      (unitaryCayleyGraph_prime_iso_top (hprime (Fin.last (k + 1))))
    let snocZ : ((i : Fin (k + 1)) → ZMod (p' i)) × ZMod (p (Fin.last (k + 1))) →
        (i : Fin (k + 2)) → ZMod (p i) :=
      fun z ↦ Fin.snoc (α := fun i : Fin (k + 2) ↦ ZMod (p i)) z.1 z.2
    let e3 : (piGraph (fun i : Fin (k + 1) ↦ (⊤ : SimpleGraph (ZMod (p' i))))).tensorProd
        (⊤ : SimpleGraph (ZMod (p (Fin.last (k + 1))))) ≃g
        piGraph (fun i : Fin (k + 2) ↦ (⊤ : SimpleGraph (ZMod (p i)))) :=
      { toEquiv :=
          { toFun := snocZ
            invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last (k + 1)))
            left_inv := fun ⟨f, x⟩ ↦ by
              apply Prod.ext
              · ext i; simp [snocZ]
              · simp [snocZ]
            right_inv := fun f ↦ by
              ext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocZ] }
        map_rel_iff' := by
          rintro ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
          change (∀ i : Fin (k + 2), snocZ (f₁, x₁) i ≠ snocZ (f₂, x₂) i) ↔
            (∀ j : Fin (k + 1), f₁ j ≠ f₂ j) ∧ x₁ ≠ x₂
          constructor
          · intro h
            refine ⟨fun j ↦ ?_, ?_⟩
            · simpa [snocZ] using h j.castSucc
            · simpa [snocZ] using h (Fin.last (k + 1))
          · rintro ⟨hf, hx⟩ i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [snocZ] using hx
            · simpa [snocZ] using hf j }
    exact ⟨(e1.trans e2).trans e3⟩

/-- A product of pairwise distinct primes is squarefree. -/
private lemma squarefree_prod_primes :
    ∀ {k : ℕ} (p : Fin k → ℕ), (∀ i, (p i).Prime) → Function.Injective p →
      Squarefree (∏ i, p i)
  | 0, _, _, _ => by simp
  | k + 1, p, hprime, hinj => by
    rw [Fin.prod_univ_castSucc]
    let p' : Fin k → ℕ := fun i ↦ p i.castSucc
    have hprime' : ∀ i, (p' i).Prime := fun i ↦ hprime i.castSucc
    have hinj' : Function.Injective p' := fun i j h ↦ Fin.castSucc_injective _ (hinj h)
    have hcop : (∏ i, p' i).Coprime (p (Fin.last k)) :=
      Nat.Coprime.prod_left fun i _ ↦
        (Nat.coprime_primes (hprime' i) (hprime (Fin.last k))).mpr
          (fun h ↦ Fin.castSucc_ne_last i (hinj h))
    exact (Nat.squarefree_mul hcop).mpr
      ⟨squarefree_prod_primes p' hprime' hinj', (hprime (Fin.last k)).squarefree⟩

/-- Strictly increasing sequence of primes exceeding a given lower bound `M`. -/
private lemma exists_strictMono_primes (M : ℕ) :
    ∃ p : ℕ → ℕ, (∀ i, (p i).Prime) ∧ StrictMono p ∧ M < p 0 := by
  let nextPrime : ℕ → ℕ := fun n ↦ Classical.choose (Nat.exists_infinite_primes (n + 1))
  have hnext_ge : ∀ n, n + 1 ≤ nextPrime n :=
    fun n ↦ (Classical.choose_spec (Nat.exists_infinite_primes (n + 1))).1
  have hnext_prime : ∀ n, (nextPrime n).Prime :=
    fun n ↦ (Classical.choose_spec (Nat.exists_infinite_primes (n + 1))).2
  let p : ℕ → ℕ := Nat.rec (nextPrime M) (fun _ prev ↦ nextPrime prev)
  have hp_prime : ∀ i, (p i).Prime := by
    intro i
    cases i with
    | zero => exact hnext_prime M
    | succ k => exact hnext_prime (p k)
  have hp_step : ∀ i, p i < p (i + 1) := fun i ↦ Nat.lt_of_succ_le (hnext_ge (p i))
  have hp_mono : StrictMono p := strictMono_nat_of_lt_succ hp_step
  exact ⟨p, hp_prime, hp_mono, Nat.lt_of_succ_le (hnext_ge M)⟩

/-- Core Erdős–Evans construction: embeds any finite simple graph `G` into a product of
`r + 1` complete graphs on `ZMod (p i)` for strictly increasing primes `p i > |V|`. -/
private lemma erdos_evans_piTop {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ (r : ℕ) (p : Fin (r + 1) → ℕ),
      (∀ i, (p i).Prime) ∧ Function.Injective p ∧
      (∀ i, Fintype.card V < p i) ∧
      Nonempty (G ↪g piGraph (fun i : Fin (r + 1) ↦ (⊤ : SimpleGraph (ZMod (p i))))) := by
  classical
  let nonEdges : Finset (V × V) :=
    Finset.univ.filter (fun z : V × V ↦ z.1 ≠ z.2 ∧ ¬ G.Adj z.1 z.2)
  let r := nonEdges.card
  let enum : Fin r ≃ nonEdges := (Fintype.equivFinOfCardEq (Fintype.card_coe nonEdges)).symm
  obtain ⟨pSeq, hp_prime, hp_mono, hp0⟩ := exists_strictMono_primes (Fintype.card V)
  let p : Fin (r + 1) → ℕ := fun i ↦ pSeq i.val
  have hp_prime' : ∀ i, (p i).Prime := fun i ↦ hp_prime i.val
  have hp_inj : Function.Injective p := fun i j h ↦ Fin.ext (hp_mono.injective h)
  have hp_gt : ∀ i, Fintype.card V < p i := fun i ↦
    lt_of_lt_of_le hp0 (hp_mono.monotone (Nat.zero_le i.val))
  let idx : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hcast_inj : ∀ (i : Fin (r + 1)) {a b : V},
      ((idx a : ℕ) : ZMod (p i)) = ((idx b : ℕ) : ZMod (p i)) → a = b := by
    intro i a b h
    have ha : (idx a : ℕ) < p i := lt_trans (idx a).isLt (hp_gt i)
    have hb : (idx b : ℕ) < p i := lt_trans (idx b).isLt (hp_gt i)
    have hval := congrArg ZMod.val h
    have _ : NeZero (p i) := ⟨(hp_prime' i).ne_zero⟩
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
    exact idx.injective (Fin.ext hval)
  let φ : V → (∀ i : Fin (r + 1), ZMod (p i)) := fun v i ↦
    Fin.cases ((idx v : ℕ) : ZMod (p 0))
      (fun j ↦
        let pair := (enum j).1
        if v = pair.2 then ((idx pair.1 : ℕ) : ZMod (p j.succ))
        else ((idx v : ℕ) : ZMod (p j.succ)))
      i
  have hφ_inj : Function.Injective φ := by
    intro u v h
    have h0 := congrFun h 0
    exact hcast_inj 0 h0
  refine ⟨r, p, hp_prime', hp_inj, hp_gt, ⟨{ toFun := φ, inj' := hφ_inj, map_rel_iff' := ?_ }⟩⟩
  intro u v
  change (∀ i : Fin (r + 1), φ u i ≠ φ v i) ↔ G.Adj u v
  constructor
  · intro hall
    have huv : u ≠ v := fun h ↦ hall 0 (by rw [h])
    by_contra hnot
    have hmem : (u, v) ∈ nonEdges := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hnot⟩
    let j : Fin r := enum.symm ⟨(u, v), hmem⟩
    have hj : (enum j).1 = (u, v) := by simp [j]
    have hneq := hall j.succ
    apply hneq
    dsimp only [φ]
    simp only [Fin.cases_succ, hj, huv, ↓reduceIte]
  · intro hadj i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro h0
      exact G.ne_of_adj hadj (hcast_inj 0 h0)
    · intro hEq
      dsimp only [φ] at hEq
      simp only [Fin.cases_succ] at hEq
      set pair := (enum j).1
      have hpair_prop : pair.1 ≠ pair.2 ∧ ¬ G.Adj pair.1 pair.2 :=
        (Finset.mem_filter.mp (enum j).2).2
      split_ifs at hEq with hu hv hv
      · exact G.ne_of_adj hadj (hu.trans hv.symm)
      · have hv1 : pair.1 = v := hcast_inj j.succ hEq
        exact hpair_prop.2 (by rw [hv1, ← hu]; exact G.adj_symm hadj)
      · have hu1 : u = pair.1 := hcast_inj j.succ hEq
        exact hpair_prop.2 (by rw [← hu1, ← hv]; exact hadj)
      · exact G.ne_of_adj hadj (hcast_inj j.succ hEq)

/-- Erdős–Evans theorem: every finite simple graph is an induced subgraph of the unitary Cayley
graph on `ZMod n` for some squarefree positive integer `n`. -/
theorem erdos_evans_unitaryCayleyGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ n : ℕ, 1 ≤ n ∧ Squarefree n ∧ Nonempty (G ↪g SimpleGraph.unitaryCayleyGraph n) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r, p, hprime, hinj, _, ⟨e⟩⟩ := erdos_evans_piTop G
  obtain ⟨iso⟩ := unitaryCayleyGraph_prod_primes_iso p hprime hinj
  refine ⟨∏ i, p i, ?_, squarefree_prod_primes p hprime hinj, ⟨e.trans iso.symm.toEmbedding⟩⟩
  exact Finset.prod_pos fun i _ ↦ (hprime i).pos

end ErdosEvans

section FunctionFieldUniversality

variable {K : Type*} [Field K]

/-- Over a finite field `K`, there exists a monic irreducible polynomial of every positive
degree `m ≥ 1`. -/
theorem exists_monic_irreducible_natDegree [Finite K] {m : ℕ} (hm : 1 ≤ m) :
    ∃ h : K[X], h.Monic ∧ Irreducible h ∧ h.natDegree = m :=
  TauCeti.exists_monic_irreducible_natDegree_eq K m (by omega)

/-- For an irreducible polynomial `h`, `gcdGraph h {1}` is the complete graph on `PolyQuot h`. -/
private def gcdGraph_irreducible_iso_top {h : K[X]} (hh : Irreducible h) :
    gcdGraph h {1} ≃g (⊤ : SimpleGraph (PolyQuot h)) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro u v
    have hmax : (Ideal.span ({h} : Set K[X])).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible hh
    let _ : Field (PolyQuot h) := Ideal.Quotient.field (Ideal.span ({h} : Set K[X]))
    change u ≠ v ↔ (gcdGraph h {1}).Adj u v
    rw [gcdGraph_adj, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hh.ne_zero]
    refine ⟨fun hne ↦ ⟨hne, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)⟩, fun h ↦ h.1⟩

/-- For any non-unit monic polynomial `h : K[X]`, constant polynomials embed `(⊤ : SimpleGraph K)`
into `gcdGraph h {1}`. -/
private noncomputable def topEmbedding_gcdGraph_of_monic_ne_one {h : K[X]} (hh : h.Monic)
    (hh1 : h ≠ 1) :
    (⊤ : SimpleGraph K) ↪g gcdGraph h {1} where
  toFun c := mkQ h (C c)
  inj' a b hab := by
    rw [mkQ_eq_iff, ← map_sub] at hab
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hu : IsUnit (C (a - b)) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hsub)
    exact hh1 (monic_eq_one_of_dvd_one hh (dvd_trans hab (isUnit_iff_dvd_one.mp hu)))
  map_rel_iff' := by
    intro a b
    change (gcdGraph h {1}).Adj (mkQ h (C a)) (mkQ h (C b)) ↔ a ≠ b
    rw [gcdGraph_adj, Set.mem_singleton_iff, polyGcdMod_eq_one_iff_isUnit hh.ne_zero]
    constructor
    · rintro ⟨hne, _⟩ hab
      exact hne (by rw [hab])
    · intro hne
      have hu : IsUnit (a - b) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
      have hunit : IsUnit (mkQ h (C a) - mkQ h (C b)) := by
        rw [← map_sub, ← map_sub]
        exact hu.map ((mkQ h).comp C)
      refine ⟨fun heq ↦ ?_, hunit⟩
      rw [heq, sub_self] at hunit
      have hnt : Nontrivial (PolyQuot h) := by
        rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
        exact fun hdvd ↦ hh1 (monic_eq_one_of_dvd_one hh hdvd)
      exact not_isUnit_zero hunit

/-- Iterated CRT isomorphism for a pairwise coprime family of non-unit monic polynomials. -/
private lemma gcdGraph_prod_coprime_iso :
    ∀ {k : ℕ} (h : Fin (k + 1) → K[X]),
      (∀ i, (h i).Monic) → (∀ i, h i ≠ 1) →
      Pairwise (fun i j ↦ IsCoprime (h i) (h j)) →
      Nonempty (gcdGraph (∏ i, h i) {1} ≃g piGraph (fun i : Fin (k + 1) ↦ gcdGraph (h i) {1}))
  | 0, h, _, _, _ => by
    rw [Fin.prod_univ_one]
    exact ⟨{
      toEquiv :=
        { toFun := fun x i ↦ (Fin.eq_zero i).symm ▸ x
          invFun := fun f ↦ f 0
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ by
            ext i
            obtain rfl : i = 0 := Fin.eq_zero i
            rfl }
      map_rel_iff' := by
        intro a b
        change (∀ i : Fin 1, (gcdGraph (h i) {1}).Adj
            ((Fin.eq_zero i).symm ▸ a) ((Fin.eq_zero i).symm ▸ b)) ↔
          (gcdGraph (h 0) {1}).Adj a b
        constructor
        · intro h'
          exact h' 0
        · intro h' i
          obtain rfl : i = 0 := Fin.eq_zero i
          exact h' }⟩
  | k + 1, h, hmon, hne1, hcop => by
    rw [Fin.prod_univ_castSucc]
    let h' : Fin (k + 1) → K[X] := fun i ↦ h i.castSucc
    have hmon' : ∀ i, (h' i).Monic := fun i ↦ hmon i.castSucc
    have hne1' : ∀ i, h' i ≠ 1 := fun i ↦ hne1 i.castSucc
    have hcop' : Pairwise (fun i j ↦ IsCoprime (h' i) (h' j)) :=
      fun i j hij ↦ hcop (fun eq ↦ hij (Fin.castSucc_injective _ eq))
    obtain ⟨ih⟩ := gcdGraph_prod_coprime_iso h' hmon' hne1' hcop'
    have hprod_mon : (∏ i, h' i).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hmon' i)
    have hprod_ne1 : ∏ i, h' i ≠ 1 := by
      intro heq
      have hdvd : h' 0 ∣ 1 := heq ▸ Finset.dvd_prod_of_mem h' (Finset.mem_univ 0)
      exact hne1' 0 (monic_eq_one_of_dvd_one (hmon' 0) hdvd)
    have hcop_last : IsCoprime (∏ i, h' i) (h (Fin.last (k + 1))) :=
      IsCoprime.prod_left fun i _ ↦ hcop (Fin.castSucc_ne_last i)
    let e1 := unitaryCayleyMulIso hprod_mon (hmon (Fin.last (k + 1))) hcop_last hprod_ne1
      (hne1 (Fin.last (k + 1)))
    let e2 := SimpleGraph.Iso.tensorProdCongr ih
      (SimpleGraph.Iso.refl (G := gcdGraph (h (Fin.last (k + 1))) {1}))
    let snocP : ((i : Fin (k + 1)) → PolyQuot (h' i)) × PolyQuot (h (Fin.last (k + 1))) →
        (i : Fin (k + 2)) → PolyQuot (h i) :=
      fun z ↦ Fin.snoc (α := fun i : Fin (k + 2) ↦ PolyQuot (h i)) z.1 z.2
    let e3 : (piGraph (fun i : Fin (k + 1) ↦ gcdGraph (h' i) {1})).tensorProd
        (gcdGraph (h (Fin.last (k + 1))) {1}) ≃g
        piGraph (fun i : Fin (k + 2) ↦ gcdGraph (h i) {1}) :=
      { toEquiv :=
          { toFun := snocP
            invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last (k + 1)))
            left_inv := fun ⟨f, x⟩ ↦ by
              apply Prod.ext
              · ext i; simp [snocP]
              · simp [snocP]
            right_inv := fun f ↦ by
              ext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocP] }
        map_rel_iff' := by
          rintro ⟨f₁, x₁⟩ ⟨f₂, x₂⟩
          change (∀ i : Fin (k + 2),
              (gcdGraph (h i) {1}).Adj (snocP (f₁, x₁) i) (snocP (f₂, x₂) i)) ↔
            (∀ j : Fin (k + 1), (gcdGraph (h' j) {1}).Adj (f₁ j) (f₂ j)) ∧
              (gcdGraph (h (Fin.last (k + 1))) {1}).Adj x₁ x₂
          constructor
          · intro hall
            refine ⟨fun j ↦ ?_, ?_⟩
            · simpa [snocP] using hall j.castSucc
            · simpa [snocP] using hall (Fin.last (k + 1))
          · rintro ⟨hf, hx⟩ i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simpa [snocP] using hx
            · simpa [snocP] using hf j }
    exact ⟨(e1.trans e2).trans e3⟩

/-- For pairwise distinct monic irreducible polynomials `h : Fin d → K[X]`,
`polyOmega (∏ i, h i) = d`. -/
private lemma polyOmega_prod_irreducibles {d : ℕ} (h : Fin d → K[X])
    (hmon : ∀ i, (h i).Monic) (hirr : ∀ i, Irreducible (h i)) (hinj : Function.Injective h) :
    polyOmega (∏ i, h i) = d := by
  classical
  rw [polyOmega_def]
  have hprod0 : (∏ i, h i) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hmon i)).ne_zero
  have hset : (UniqueFactorizationMonoid.normalizedFactors (∏ i, h i)).toFinset =
      Finset.univ.image h := by
    ext q
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hq
      have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hqnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hq
      have hqmon : q.Monic := hqnorm ▸ Polynomial.monic_normalize hqirr.ne_zero
      have hqdvd : q ∣ ∏ i, h i := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
      have hex : ∃ i : Fin d, q ∣ h i := by
        have haux : ∀ s : Finset (Fin d), q ∣ s.prod h → ∃ i ∈ s, q ∣ h i := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro h1
            exact (hqirr.not_isUnit (isUnit_of_dvd_one (by simpa using h1))).elim
          | @insert a s ha ih =>
            intro hd
            rw [Finset.prod_insert ha] at hd
            rcases hqirr.prime.dvd_mul.mp hd with h1 | h2
            · exact ⟨a, Finset.mem_insert_self a s, h1⟩
            · obtain ⟨b, hb, hdb⟩ := ih h2
              exact ⟨b, Finset.mem_insert_of_mem hb, hdb⟩
        obtain ⟨i, _, hi⟩ := haux Finset.univ hqdvd
        exact ⟨i, hi⟩
      obtain ⟨i, hqi⟩ := hex
      obtain ⟨w, hw⟩ := hqi
      have hass : Associated q (h i) := by
        rcases (hirr i).isUnit_or_isUnit hw with hu1 | hu2
        · exact (hqirr.not_isUnit hu1).elim
        · obtain ⟨u, rfl⟩ := hu2
          exact ⟨u, hw.symm⟩
      exact ⟨i, (monic_eq_of_associated hqmon (hmon i) hass).symm⟩
    · rintro ⟨i, rfl⟩
      have hdvd : h i ∣ ∏ j, h j := Finset.dvd_prod_of_mem h (Finset.mem_univ i)
      obtain ⟨q, hqmem, hass⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hprod0 (hirr i) hdvd
      have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqmem
      have hqnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hqmem
      have hqmon : q.Monic := hqnorm ▸ Polynomial.monic_normalize hqirr.ne_zero
      have heq : q = h i := monic_eq_of_associated hqmon (hmon i) hass.symm
      exact heq ▸ hqmem
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Helper: `2 ≤ Fintype.card K` for any finite field `K`. -/
private lemma two_le_card_field [Fintype K] : 2 ≤ Fintype.card K :=
  Fintype.one_lt_card

/-- Two distinct monic irreducible polynomials are coprime. -/
private lemma isCoprime_of_irreducible_ne {p q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (hpirr : Irreducible p) (hqirr : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q := by
  refine (polyGcd_eq_one_iff_isCoprime hq.ne_zero).mp ?_
  have hdvd : polyGcd p q ∣ p := polyGcd_dvd_left p q
  obtain ⟨w, hw⟩ := hdvd
  rcases hpirr.isUnit_or_isUnit hw with hu1 | hu2
  · exact monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero hq.ne_zero)
      (isUnit_iff_dvd_one.mp hu1)
  · obtain ⟨u, rfl⟩ := hu2
    have hpdvd : p ∣ q := by
      have hp_gcd : p ∣ polyGcd p q := ⟨(u⁻¹ : K[X]ˣ), by
        have hu_inv : (u : K[X]) * (u⁻¹ : K[X]ˣ) = 1 := by exact_mod_cast u.mul_inv
        calc polyGcd p q = polyGcd p q * ((u : K[X]) * (u⁻¹ : K[X]ˣ)) := by rw [hu_inv, mul_one]
          _ = (polyGcd p q * (u : K[X])) * (u⁻¹ : K[X]ˣ) := by ring
          _ = p * (u⁻¹ : K[X]ˣ) := by rw [← hw]⟩
      exact dvd_trans hp_gcd (polyGcd_dvd_right p q)
    obtain ⟨v, hv⟩ := hpdvd
    rcases hqirr.isUnit_or_isUnit hv with hu3 | hu4
    · exact (hpirr.not_isUnit hu3).elim
    · obtain ⟨u', rfl⟩ := hu4
      exact (hne (monic_eq_of_associated hp hq ⟨u', hv.symm⟩)).elim

/-- An irreducible polynomial not dividing `g` is coprime to `g`. -/
private lemma isCoprime_of_irreducible_not_dvd {p g : K[X]} (hpirr : Irreducible p)
    (hg : g ≠ 0) (hndvd : ¬ p ∣ g) :
    IsCoprime p g := by
  refine (polyGcd_eq_one_iff_isCoprime hg).mp ?_
  have hdvd : polyGcd p g ∣ p := polyGcd_dvd_left p g
  obtain ⟨w, hw⟩ := hdvd
  rcases hpirr.isUnit_or_isUnit hw with hu1 | hu2
  · exact monic_eq_one_of_dvd_one (polyGcd_monic_of_ne_zero hg) (isUnit_iff_dvd_one.mp hu1)
  · obtain ⟨u, rfl⟩ := hu2
    have hp_gcd : p ∣ polyGcd p g := ⟨(u⁻¹ : K[X]ˣ), by
      have hu_inv : (u : K[X]) * (u⁻¹ : K[X]ˣ) = 1 := by exact_mod_cast u.mul_inv
      calc polyGcd p g = polyGcd p g * ((u : K[X]) * (u⁻¹ : K[X]ˣ)) := by rw [hu_inv, mul_one]
        _ = (polyGcd p g * (u : K[X])) * (u⁻¹ : K[X]ˣ) := by ring
        _ = p * (u⁻¹ : K[X]ˣ) := by rw [← hw]⟩
    exact (hndvd (dvd_trans hp_gcd (polyGcd_dvd_right p g))).elim

/-- Function-field Erdős–Evans universality: for any finite simple graph `G` and finite field `K`,
there exists `r ≥ 1` such that for every `d ≥ r`, some monic `F : K[X]` has `polyOmega F = d`
and contains `G` as an induced subgraph of `gcdGraph F {1}`. -/
theorem exists_induced_unitary_polyOmega [Finite K] {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ d ≥ r, ∃ F : K[X],
      F.Monic ∧ polyOmega F = d ∧ Nonempty (G ↪g gcdGraph F {1}) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r₀, p, hp_prime, hp_inj, hp_gt, ⟨e⟩⟩ := erdos_evans_piTop G
  refine ⟨r₀ + 1, Nat.succ_pos r₀, ?_⟩
  intro d hd
  let M : ℕ := (Finset.univ.sup p) + Fintype.card V + 1
  have hq_ge : 2 ≤ Fintype.card K := two_le_card_field
  have hex_h : ∀ i : Fin d, ∃ h : K[X], h.Monic ∧ Irreducible h ∧ h.natDegree = M + i.val + 1 :=
    fun i ↦ exists_monic_irreducible_natDegree (by omega)
  let h : Fin d → K[X] := fun i ↦ Classical.choose (hex_h i)
  have hh_mon : ∀ i, (h i).Monic := fun i ↦ (Classical.choose_spec (hex_h i)).1
  have hh_irr : ∀ i, Irreducible (h i) := fun i ↦ (Classical.choose_spec (hex_h i)).2.1
  have hh_deg : ∀ i, (h i).natDegree = M + i.val + 1 :=
    fun i ↦ (Classical.choose_spec (hex_h i)).2.2
  have hh_inj : Function.Injective h := by
    intro i j hij
    have hd_eq := congrArg Polynomial.natDegree hij
    rw [hh_deg i, hh_deg j] at hd_eq
    exact Fin.ext (by omega)
  have hh_ne1 : ∀ i, h i ≠ 1 := fun i heq ↦ (hh_irr i).not_isUnit (heq ▸ isUnit_one)
  have hh_cop : Pairwise (fun i j ↦ IsCoprime (h i) (h j)) := fun i j hij ↦
    isCoprime_of_irreducible_ne (hh_mon i) (hh_mon j) (hh_irr i) (hh_irr j)
      (fun eq ↦ hij (hh_inj eq))
  have hd_pos : 0 < d := by omega
  let d' := d - 1
  have hd_eq : d = d' + 1 := by omega
  let F : K[X] := ∏ i : Fin d, h i
  have hF_mon : F.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hh_mon i)
  have hF_omega : polyOmega F = d := polyOmega_prod_irreducibles h hh_mon hh_irr hh_inj
  refine ⟨F, hF_mon, hF_omega, ?_⟩
  let h' : Fin (d' + 1) → K[X] := fun i ↦ h (Fin.cast hd_eq.symm i)
  have hh'_mon : ∀ i, (h' i).Monic := fun i ↦ hh_mon _
  have hh'_irr : ∀ i, Irreducible (h' i) := fun i ↦ hh_irr _
  have hh'_ne1 : ∀ i, h' i ≠ 1 := fun i ↦ hh_ne1 _
  have hh'_cop : Pairwise (fun i j ↦ IsCoprime (h' i) (h' j)) :=
    fun i j hij ↦ hh_cop (fun eq ↦ hij (by simpa [Fin.ext_iff] using eq))
  have hF_eq : F = ∏ i : Fin (d' + 1), h' i := by
    dsimp only [F, h']
    exact Fintype.prod_equiv (finCongr hd_eq) h h' (fun i ↦ by
      change h i = h (Fin.cast hd_eq.symm (finCongr hd_eq i))
      congr 1)
  obtain ⟨isoProd⟩ := gcdGraph_prod_coprime_iso h' hh'_mon hh'_ne1 hh'_cop
  have hcard_gt_p : ∀ (i : Fin (d' + 1)) (j : Fin (r₀ + 1)),
      p j ≤ Nat.card (PolyQuot (h' i)) := by
    intro i j
    rw [natCard_polyQuot (hh'_mon i).ne_zero, hh_deg]
    have hpj_le : p j ≤ Finset.univ.sup p := Finset.le_sup (f := p) (Finset.mem_univ j)
    have hpow : M + (Fin.cast hd_eq.symm i).val + 1 ≤
        (Fintype.card K) ^ (M + (Fin.cast hd_eq.symm i).val + 1) := by
      have h1 : M + (Fin.cast hd_eq.symm i).val + 1 <
          2 ^ (M + (Fin.cast hd_eq.symm i).val + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (M + (Fin.cast hd_eq.symm i).val + 1) ≤
          (Fintype.card K) ^ (M + (Fin.cast hd_eq.symm i).val + 1) :=
        Nat.pow_le_pow_left hq_ge _
      omega
    omega
  have hcard_gt_V : ∀ i : Fin (d' + 1), Fintype.card V ≤ Nat.card (PolyQuot (h' i)) := by
    intro i
    rw [natCard_polyQuot (hh'_mon i).ne_zero, hh_deg]
    have hpow : M + (Fin.cast hd_eq.symm i).val + 1 ≤
        (Fintype.card K) ^ (M + (Fin.cast hd_eq.symm i).val + 1) := by
      have h1 : M + (Fin.cast hd_eq.symm i).val + 1 <
          2 ^ (M + (Fin.cast hd_eq.symm i).val + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (M + (Fin.cast hd_eq.symm i).val + 1) ≤
          (Fintype.card K) ^ (M + (Fin.cast hd_eq.symm i).val + 1) :=
        Nat.pow_le_pow_left hq_ge _
      omega
    omega
  have hex_embP : ∀ (i : Fin (d' + 1)) (hi : i.val < r₀ + 1),
      Nonempty (ZMod (p ⟨i.val, hi⟩) ↪ PolyQuot (h' i)) := by
    intro i hi
    have _ : NeZero (p ⟨i.val, hi⟩) := ⟨(hp_prime ⟨i.val, hi⟩).ne_zero⟩
    have _ : Finite (PolyQuot (h' i)) := polyQuot_finite (hh'_mon i).ne_zero
    let _ : Fintype (PolyQuot (h' i)) := Fintype.ofFinite _
    have hle : Fintype.card (ZMod (p ⟨i.val, hi⟩)) ≤ Fintype.card (PolyQuot (h' i)) := by
      rw [ZMod.card, ← Nat.card_eq_fintype_card (α := PolyQuot (h' i))]
      exact hcard_gt_p i ⟨i.val, hi⟩
    exact Function.Embedding.nonempty_of_card_le hle
  have hex_embV : ∀ i : Fin (d' + 1), Nonempty (V ↪ PolyQuot (h' i)) := by
    intro i
    have _ : Finite (PolyQuot (h' i)) := polyQuot_finite (hh'_mon i).ne_zero
    let _ : Fintype (PolyQuot (h' i)) := Fintype.ofFinite _
    have hle : Fintype.card V ≤ Fintype.card (PolyQuot (h' i)) := by
      rw [← Nat.card_eq_fintype_card (α := PolyQuot (h' i))]
      exact hcard_gt_V i
    exact Function.Embedding.nonempty_of_card_le hle
  let φ : V → (∀ i : Fin (d' + 1), PolyQuot (h' i)) := fun v i ↦
    if hi : i.val < r₀ + 1 then
      Classical.choice (hex_embP i hi) (e v ⟨i.val, hi⟩)
    else
      Classical.choice (hex_embV i) v
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    apply e.injective
    ext j
    have hj_lt : j.val < d' + 1 := by omega
    let i : Fin (d' + 1) := ⟨j.val, hj_lt⟩
    have hi := congrFun huv i
    have hlt : i.val < r₀ + 1 := j.isLt
    dsimp only [φ] at hi
    simp only [hlt, ↓reduceDIte] at hi
    exact (Classical.choice (hex_embP i hlt)).injective hi
  let embPi : G ↪g piGraph (fun i : Fin (d' + 1) ↦ gcdGraph (h' i) {1}) :=
    { toFun := φ
      inj' := hφ_inj
      map_rel_iff' := by
        intro u v
        have hadj_irr : ∀ i (a b : PolyQuot (h' i)),
            (gcdGraph (h' i) {1}).Adj a b ↔ a ≠ b := fun i a b ↦ by
          simpa using (gcdGraph_irreducible_iso_top (hh'_irr i)).map_rel_iff.symm
        change (∀ i : Fin (d' + 1), (gcdGraph (h' i) {1}).Adj (φ u i) (φ v i)) ↔ G.Adj u v
        simp only [hadj_irr]
        constructor
        · intro hall
          rw [← e.map_rel_iff]
          intro j
          have hj_lt : j.val < d' + 1 := by omega
          let i : Fin (d' + 1) := ⟨j.val, hj_lt⟩
          have hi := hall i
          have hlt : i.val < r₀ + 1 := j.isLt
          dsimp only [φ] at hi
          simp only [hlt, ↓reduceDIte] at hi
          exact fun heq ↦ hi (congrArg _ heq)
        · intro hadj i
          dsimp only [φ]
          split_ifs with hlt
          · have hne : e u ⟨i.val, hlt⟩ ≠ e v ⟨i.val, hlt⟩ := (e.map_rel_iff.mpr hadj) ⟨i.val, hlt⟩
            exact fun heq ↦ hne ((Classical.choice (hex_embP i hlt)).injective heq)
          · exact fun heq ↦ G.ne_of_adj hadj ((Classical.choice (hex_embV i)).injective heq) }
  rw [hF_eq]
  exact ⟨embPi.trans isoProd.symm.toEmbedding⟩

/-- Every finite simple graph embeds as an induced subgraph of `gcdGraph f D` for some monic `f`
and a set `D` of `k` proper monic divisors of `f`, for any `k ≥ 1`. -/
theorem exists_induced_gcdGraph_card [Finite K] {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (f : K[X]) (D : Finset K[X]),
      f.Monic ∧ D.card = k ∧ (∀ d ∈ D, d ∈ properMonicDivisors f) ∧
        Nonempty (G ↪g gcdGraph f (D : Set K[X])) := by
  classical
  obtain ⟨r, hr, hprop⟩ := exists_induced_unitary_polyOmega (K := K) G
  let d := max r k
  obtain ⟨F, hFmon, hFomega, ⟨eG⟩⟩ := hprop d (le_max_left r k)
  let S : Finset K[X] := (UniqueFactorizationMonoid.normalizedFactors F).toFinset
  have hScard : k - 1 ≤ S.card := by
    rw [← polyOmega_def]
    omega
  obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hScard
  obtain ⟨h₀, hh₀mon, hh₀irr, hh₀deg⟩ :=
    exists_monic_irreducible_natDegree (K := K) (m := F.natDegree + 1) (by omega)
  have hh₀_notS' : h₀ ∉ S' := by
    intro hmem
    have hmemS : h₀ ∈ S := hS'sub hmem
    have hdvd : h₀ ∣ F :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hmemS)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hFmon.ne_zero
    omega
  have hFdeg_pos : 1 ≤ F.natDegree := by
    have hSpos : 0 < S.card := by
      rw [← polyOmega_def]
      omega
    obtain ⟨q, hqS⟩ := Finset.card_pos.mp hSpos
    have hqmem := Multiset.mem_toFinset.mp hqS
    have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqmem
    have hqdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqmem
    have hqdeg : 1 ≤ q.natDegree := by
      by_contra h0
      have h0' : q.natDegree = 0 := by omega
      have hu : IsUnit q := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0']
        refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
        intro hc
        exact hqirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hc, map_zero])
      exact hqirr.not_isUnit hu
    exact le_trans hqdeg (Polynomial.natDegree_le_of_dvd hqdvd hFmon.ne_zero)
  let f : K[X] := h₀ * F
  let D : Finset K[X] := insert h₀ S'
  have hfmon : f.Monic := hh₀mon.mul hFmon
  have hfdeg : f.natDegree = h₀.natDegree + F.natDegree :=
    Polynomial.natDegree_mul hh₀mon.ne_zero hFmon.ne_zero
  have hDirr : ∀ q ∈ D, q.Monic ∧ Irreducible q ∧ q ∣ f ∧ q.natDegree < f.natDegree := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS'
    · refine ⟨hh₀mon, hh₀irr, dvd_mul_right _ _, by omega⟩
    · have hqmem := Multiset.mem_toFinset.mp (hS'sub hqS')
      have hqirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqmem
      have hqnorm := UniqueFactorizationMonoid.normalize_normalized_factor q hqmem
      have hqmon : q.Monic := hqnorm ▸ Polynomial.monic_normalize hqirr.ne_zero
      have hqdvdF : q ∣ F := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hqmem
      have hqdeg : q.natDegree ≤ F.natDegree := Polynomial.natDegree_le_of_dvd hqdvdF hFmon.ne_zero
      refine ⟨hqmon, hqirr, dvd_mul_of_dvd_right hqdvdF h₀, by omega⟩
  have hDprop : ∀ q ∈ D, q ∈ properMonicDivisors f := by
    intro q hq
    obtain ⟨hqmon, _, hqdvd, hqlt⟩ := hDirr q hq
    refine mem_properMonicDivisors.mpr ⟨hqmon, hqdvd, fun heq ↦ ?_⟩
    rw [heq] at hqlt
    exact lt_irrefl _ hqlt
  have hDcard : D.card = k := by
    rw [Finset.card_insert_of_notMem hh₀_notS', hS'card]
    omega
  have hideal : idealDivisors h₀ (D : Set K[X]) = {1} := by
    ext w
    rw [mem_idealDivisors, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwmon, hmem⟩
      have hmul_irr : Irreducible (h₀ * w) := (hDirr (h₀ * w) hmem).2.1
      rcases hmul_irr.isUnit_or_isUnit rfl with hu₀ | huw
      · exact (hh₀irr.not_isUnit hu₀).elim
      · exact monic_eq_one_of_dvd_one hwmon (isUnit_iff_dvd_one.mp huw)
    · rintro rfl
      refine ⟨Polynomial.monic_one, ?_⟩
      rw [mul_one]
      exact Finset.mem_insert_self h₀ S'
  have hf_div : f / h₀ = F := mul_div_cancel_left₀ F hh₀mon.ne_zero
  let isoI := inducedIdealIso hfmon hh₀mon (dvd_mul_right h₀ F) (D : Set K[X])
  rw [hf_div, hideal] at isoI
  refine ⟨f, D, hfmon, hDcard, hDprop,
    ⟨(eG.trans isoI.symm.toEmbedding).trans (SimpleGraph.Embedding.induce _)⟩⟩

/-- Clique number upper bound: if `g ∣ f` is a monic common multiple of `D` with `g ∉ D`, then
every clique of `gcdGraph f D` has cardinality at most `Nat.card (PolyQuot g)`. -/
theorem card_clique_le_of_lcm_notMem [Finite K] {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hgf : g ∣ f) {D : Set K[X]} (hDg : ∀ d ∈ D, d ∣ g) (hgD : g ∉ D)
    {s : Finset (PolyQuot f)} (hs : (gcdGraph f D).IsClique (s : Set (PolyQuot f))) :
    s.card ≤ Nat.card (PolyQuot g) := by
  classical
  have _ : Finite (PolyQuot g) := polyQuot_finite hg.ne_zero
  let _ : Fintype (PolyQuot g) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (projMap hgf) (s : Set (PolyQuot f)) := by
    intro a ha b hb hab
    by_contra hne
    have hadj : (gcdGraph f D).Adj a b := hs ha hb hne
    have hdD : polyGcdMod f (a - b) ∈ D := (gcdGraph_adj.mp hadj).2
    have hdg : polyGcdMod f (a - b) ∣ g := hDg _ hdD
    obtain ⟨p, hp⟩ := mkQ_surjective f (a - b)
    have hgp : g ∣ p := by
      have h0 : projMap hgf (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rw [← hp, projMap_mkQ, mkQ_eq_zero_iff] at h0
      exact h0
    have hgd : g ∣ polyGcdMod f (a - b) := by
      rw [← hp, polyGcdMod_mkQ]
      exact dvd_polyGcd hgp hgf
    have hmon : (polyGcdMod f (a - b)).Monic := polyGcdMod_monic hf.ne_zero (a - b)
    have heq : polyGcdMod f (a - b) = g :=
      monic_eq_of_associated hmon hg (associated_of_dvd_dvd hdg hgd)
    exact hgD (heq ▸ hdD)
  calc
    s.card = (s.image (projMap hgf)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card (PolyQuot g) := rfl

end FunctionFieldUniversality

section FieldExtensionUniversality

/-- For any finite simple graph `G` and any nonempty finite set `D` of monic polynomials over a
finite field `K`, there exist a finite field extension `L / K` (`ι : K →+* L`) and a monic
polynomial `f : L[X]` properly divisible by every `d.map ι` (`d ∈ D`) such that `G` embeds as
an induced subgraph of `gcdGraph f (Polynomial.map ι '' (D : Set K[X]))`. -/
theorem exists_field_extension_induced_gcdGraph.{u} {K : Type u} {V : Type*} [Field K] [Finite K]
    [Finite V] (G : SimpleGraph V) (D : Finset K[X]) (hDne : D.Nonempty)
    (hDmon : ∀ d ∈ D, d.Monic) :
    ∃ (L : Type u) (_ : Field L) (_ : Fintype L) (ι : K →+* L) (f : L[X]),
      f.Monic ∧ (∀ d ∈ D, d.map ι ∣ f) ∧ (∀ d ∈ D, d.map ι ≠ f) ∧
        Nonempty (G ↪g gcdGraph f (Polynomial.map ι '' (D : Set K[X]))) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r₀, p, hp_prime, hp_inj, hp_gt, ⟨eG⟩⟩ := erdos_evans_piTop G
  let M : ℕ := (Finset.univ.sup p) + Fintype.card V + 1
  obtain ⟨P, hPmon, hPirr, hPdeg⟩ :=
    exists_monic_irreducible_natDegree (K := K) (m := M) (by omega)
  let _ : Fact (Irreducible P) := ⟨hPirr⟩
  let L := AdjoinRoot P
  have _ : Finite L := polyQuot_finite hPmon.ne_zero
  let instFinL : Fintype L := Fintype.ofFinite L
  let ι : K →+* L := AdjoinRoot.of P
  have hcardL : M ≤ Fintype.card L := by
    rw [← Nat.card_eq_fintype_card]
    change M ≤ Nat.card (PolyQuot P)
    rw [natCard_polyQuot hPmon.ne_zero, hPdeg]
    have hq_ge : 2 ≤ Fintype.card K := two_le_card_field
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ (Fintype.card K) ^ M := Nat.pow_le_pow_left hq_ge M
    omega
  let g : K[X] := ∏ d ∈ D, d
  have hgmon : g.Monic := Polynomial.monic_prod_of_monic _ _ (fun d hd ↦ hDmon d hd)
  have hex_q : ∀ i : Fin (r₀ + 1),
      ∃ q : K[X], q.Monic ∧ Irreducible q ∧ q.natDegree = g.natDegree + i.val + 1 :=
    fun i ↦ exists_monic_irreducible_natDegree (by omega)
  let q : Fin (r₀ + 1) → K[X] := fun i ↦ Classical.choose (hex_q i)
  have hq_mon : ∀ i, (q i).Monic := fun i ↦ (Classical.choose_spec (hex_q i)).1
  have hq_irr : ∀ i, Irreducible (q i) := fun i ↦ (Classical.choose_spec (hex_q i)).2.1
  have hq_deg : ∀ i, (q i).natDegree = g.natDegree + i.val + 1 :=
    fun i ↦ (Classical.choose_spec (hex_q i)).2.2
  have hq_inj : Function.Injective q := by
    intro i j hij
    have hd := congrArg Polynomial.natDegree hij
    rw [hq_deg i, hq_deg j] at hd
    exact Fin.ext (by omega)
  have hq_cop : Pairwise (fun i j ↦ IsCoprime (q i) (q j)) := fun i j hij ↦
    isCoprime_of_irreducible_ne (hq_mon i) (hq_mon j) (hq_irr i) (hq_irr j)
      (fun eq ↦ hij (hq_inj eq))
  have hq_cop_g : ∀ i, IsCoprime (q i) g := fun i ↦
    isCoprime_of_irreducible_not_dvd (hq_irr i) hgmon.ne_zero fun hdvd ↦ by
      have hle := Polynomial.natDegree_le_of_dvd hdvd hgmon.ne_zero
      rw [hq_deg i] at hle
      omega
  let h : K[X] := ∏ i : Fin (r₀ + 1), q i
  have hhmon : h.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ ↦ hq_mon i)
  have hhdeg_pos : 1 ≤ h.natDegree := by
    have hdvd : q 0 ∣ h := Finset.dvd_prod_of_mem q (Finset.mem_univ 0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hhmon.ne_zero
    rw [hq_deg 0] at hle
    omega
  obtain ⟨d₀, hd₀D, hd₀max⟩ := Finset.exists_max_image D Polynomial.natDegree hDne
  have hd₀mon : d₀.Monic := hDmon d₀ hd₀D
  have hd₀g : d₀ ∣ g := Finset.dvd_prod_of_mem id hd₀D
  let g' : K[X] := g / d₀
  have hdg' : d₀ * g' = g := by
    obtain ⟨w, hw⟩ := hd₀g
    dsimp only [g']
    rw [hw, mul_div_cancel_left₀ w hd₀mon.ne_zero]
  have hg'mon : g'.Monic := by
    have hlc : d₀.leadingCoeff * g'.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, hdg', hgmon.leadingCoeff]
    exact Polynomial.Monic.def.mpr (by simpa [hd₀mon.leadingCoeff] using hlc)
  let f : L[X] := (h * g).map ι
  have hfmon : f.Monic := (hhmon.mul hgmon).map ι
  have hdiv_all : ∀ d ∈ D, d.map ι ∣ f := fun d hd ↦
    Polynomial.map_dvd ι (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hd) h)
  have hne_all : ∀ d ∈ D, d.map ι ≠ f := by
    intro d hd heq
    have hd_deg := congrArg Polynomial.natDegree heq
    rw [(hDmon d hd).natDegree_map ι, (hhmon.mul hgmon).natDegree_map ι] at hd_deg
    have hfg : (h * g).natDegree = h.natDegree + g.natDegree :=
      Polynomial.natDegree_mul hhmon.ne_zero hgmon.ne_zero
    have hdg_le : d.natDegree ≤ g.natDegree :=
      Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem id hd) hgmon.ne_zero
    omega
  have hideal : idealDivisors (d₀.map ι) (Polynomial.map ι '' (D : Set K[X])) = {1} := by
    ext w
    rw [mem_idealDivisors, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hwmon, hmem⟩
      obtain ⟨d, hdD, hd_eq⟩ := hmem
      have hdeg := congrArg Polynomial.natDegree hd_eq
      rw [(hDmon d hdD).natDegree_map ι,
        Polynomial.natDegree_mul (hd₀mon.map ι).ne_zero hwmon.ne_zero,
        hd₀mon.natDegree_map ι] at hdeg
      have hle : d.natDegree ≤ d₀.natDegree := hd₀max d hdD
      have hw0 : w.natDegree = 0 := by omega
      exact Polynomial.eq_one_of_monic_natDegree_zero hwmon hw0
    · rintro rfl
      refine ⟨Polynomial.monic_one, ?_⟩
      rw [mul_one]
      exact ⟨d₀, hd₀D, rfl⟩
  have hf_eq : f = d₀.map ι * (h.map ι * g'.map ι) := by
    dsimp only [f]
    rw [← hdg', ← Polynomial.map_mul, ← Polynomial.map_mul]
    congr 1
    ring
  have hf_div : f / d₀.map ι = h.map ι * g'.map ι := by
    rw [hf_eq, mul_div_cancel_left₀ _ (hd₀mon.map ι).ne_zero]
  let isoI := inducedIdealIso hfmon (hd₀mon.map ι) (hdiv_all d₀ hd₀D)
    (Polynomial.map ι '' (D : Set K[X]))
  rw [hf_div, hideal] at isoI
  have hex_embP : ∀ j : Fin (r₀ + 1), Nonempty (ZMod (p j) ↪ L) := by
    intro j
    have _ : NeZero (p j) := ⟨(hp_prime j).ne_zero⟩
    have hle : Fintype.card (ZMod (p j)) ≤ Fintype.card L := by
      rw [ZMod.card]
      have hpj_le : p j ≤ Finset.univ.sup p := Finset.le_sup (f := p) (Finset.mem_univ j)
      omega
    exact Function.Embedding.nonempty_of_card_le hle
  let qL : Fin (r₀ + 1) → L[X] := fun i ↦ (q i).map ι
  have hqL_mon : ∀ i, (qL i).Monic := fun i ↦ (hq_mon i).map ι
  have hqL_ne1 : ∀ i, qL i ≠ 1 := by
    intro i heq
    have hd := congrArg Polynomial.natDegree heq
    rw [(hq_mon i).natDegree_map ι, hq_deg i, Polynomial.natDegree_one] at hd
    omega
  have hqL_cop : Pairwise (fun i j ↦ IsCoprime (qL i) (qL j)) :=
    fun i j hij ↦ (hq_cop hij).map (Polynomial.mapRingHom ι)
  have hqL_prod : h.map ι = ∏ i : Fin (r₀ + 1), qL i := by
    dsimp only [h, qL]
    rw [Polynomial.map_prod]
  obtain ⟨isoH⟩ := gcdGraph_prod_coprime_iso qL hqL_mon hqL_ne1 hqL_cop
  let embPiH : G ↪g piGraph (fun i : Fin (r₀ + 1) ↦ gcdGraph (qL i) {1}) :=
    { toFun := fun v i ↦
        topEmbedding_gcdGraph_of_monic_ne_one (hqL_mon i) (hqL_ne1 i)
          (Classical.choice (hex_embP i) (eG v i))
      inj' := fun u v huv ↦ by
        apply eG.injective
        ext i
        have hi := congrFun huv i
        exact (Classical.choice (hex_embP i)).injective
          ((topEmbedding_gcdGraph_of_monic_ne_one (hqL_mon i) (hqL_ne1 i)).injective hi)
      map_rel_iff' := by
        intro u v
        change (∀ i : Fin (r₀ + 1),
            (gcdGraph (qL i) {1}).Adj
              (topEmbedding_gcdGraph_of_monic_ne_one (hqL_mon i) (hqL_ne1 i)
                (Classical.choice (hex_embP i) (eG u i)))
              (topEmbedding_gcdGraph_of_monic_ne_one (hqL_mon i) (hqL_ne1 i)
                (Classical.choice (hex_embP i) (eG v i)))) ↔ G.Adj u v
        rw [← eG.map_rel_iff]
        refine forall_congr' fun i ↦ ?_
        rw [(topEmbedding_gcdGraph_of_monic_ne_one (hqL_mon i) (hqL_ne1 i)).map_rel_iff,
          SimpleGraph.top_adj]
        exact (Classical.choice (hex_embP i)).injective.ne_iff }
  have hemb_h : G ↪g gcdGraph (h.map ι) {1} := by
    rw [hqL_prod]
    exact embPiH.trans isoH.symm.toEmbedding
  have hemb_hg' : G ↪g gcdGraph (h.map ι * g'.map ι) {1} := by
    by_cases hg'1 : g'.map ι = 1
    · rw [hg'1, mul_one]
      exact hemb_h
    · have hhL_mon : (h.map ι).Monic := hhmon.map ι
      have hg'L_mon : (g'.map ι).Monic := hg'mon.map ι
      have hhL_ne1 : h.map ι ≠ 1 := by
        intro heq
        have hd := congrArg Polynomial.natDegree heq
        rw [hhmon.natDegree_map ι, Polynomial.natDegree_one] at hd
        omega
      have hcop_hg' : IsCoprime (h.map ι) (g'.map ι) := by
        have hcop_hg : IsCoprime h g := IsCoprime.prod_left fun i _ ↦ hq_cop_g i
        have hcop_hg'K : IsCoprime h g' :=
          (IsCoprime.mul_right_iff.mp (hdg' ▸ hcop_hg)).2
        exact hcop_hg'K.map (Polynomial.mapRingHom ι)
      let isoMul := unitaryCayleyMulIso hhL_mon hg'L_mon hcop_hg' hhL_ne1 hg'1
      have hcardV_le : Fintype.card V ≤ Fintype.card L := by omega
      let embVL : V ↪ L := Classical.choice (Function.Embedding.nonempty_of_card_le hcardV_le)
      let embG_prod : G ↪g (gcdGraph (h.map ι) {1}).tensorProd (gcdGraph (g'.map ι) {1}) :=
        { toFun := fun v ↦
            (hemb_h v, topEmbedding_gcdGraph_of_monic_ne_one hg'L_mon hg'1 (embVL v))
          inj' := fun u v huv ↦ hemb_h.injective (Prod.mk.inj huv).1
          map_rel_iff' := by
            intro u v
            change (gcdGraph (h.map ι) {1}).Adj (hemb_h u) (hemb_h v) ∧
              (gcdGraph (g'.map ι) {1}).Adj
                (topEmbedding_gcdGraph_of_monic_ne_one hg'L_mon hg'1 (embVL u))
                (topEmbedding_gcdGraph_of_monic_ne_one hg'L_mon hg'1 (embVL v)) ↔ G.Adj u v
            rw [hemb_h.map_rel_iff,
              (topEmbedding_gcdGraph_of_monic_ne_one hg'L_mon hg'1).map_rel_iff,
              SimpleGraph.top_adj, embVL.injective.ne_iff]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, G.ne_of_adj h⟩⟩ }
      exact embG_prod.trans isoMul.symm.toEmbedding
  exact ⟨L, inferInstance, instFinL, ι, f, hfmon, hdiv_all, hne_all,
    ⟨(hemb_hg'.trans isoI.symm.toEmbedding).trans (SimpleGraph.Embedding.induce _)⟩⟩

end FieldExtensionUniversality

end Papers.arxiv_2409_01929
