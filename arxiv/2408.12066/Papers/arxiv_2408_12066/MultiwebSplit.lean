module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.WebTrace

import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.Basic

/-!
# Multiweb Split-Web Trace and Blowup Matching Sum (Eqs. (10)–(11))

Formalizes Section II.A (lines 268–338, Eqs. (10)–(11)) of
Sri Tata, *Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Rank-`N` split web (`Multiweb.splitWeb`)**: splitting each edge `e` of multiplicity `m.mult e`
   into `m.mult e` parallel edges ordered clockwise at black vertices and counterclockwise at white
   vertices preserves `N`-regularity.
2. **Blowup matching sum (`blowupMultiwebTrace`)**: signed sum of connection weights over all
   blowup matchings projecting to `m` (Eq. (11)).
3. **Factorial fiber identity**: `splitWebTrace m hN cil Φ = (∏_e (m_e)!) * blowupMultiwebTrace`
   over any commutative ring `R`, yielding `multiwebTrace = blowupMultiwebTrace` over any
   characteristic-zero field (Eq. (10) = Eq. (11)).

## Main declarations

- `Papers.arxiv_2408_12066.blowupMultiwebTrace`
- `Papers.arxiv_2408_12066.Multiweb.splitWeb`
- `Papers.arxiv_2408_12066.splitWebTrace`, `Papers.arxiv_2408_12066.multiwebTrace`
- `Papers.arxiv_2408_12066.splitWebTrace_eq_factorialProd_mul_blowupMultiwebTrace`
- `Papers.arxiv_2408_12066.multiwebTrace_eq_blowupMultiwebTrace`
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv TauCeti
open scoped BigOperators

universe u v

section MultiwebSplitTrace

variable {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}

/-- **Blowup matching sum** for a multiweb `m` (Eq. (11)). -/
noncomputable def blowupMultiwebTrace {R : Type v} [CommRing R] (m : Multiweb Γ N)
    (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) : R :=
  ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
    (M.blowupSign cil : R) * M.connectionWeight Φ

theorem blowupMultiwebTrace_def {R : Type v} [CommRing R] (m : Multiweb Γ N) (cil : Ciliation Γ)
    (Φ : GraphConnection Γ N R) :
    blowupMultiwebTrace m cil Φ =
      ∑ M ∈ Finset.univ.filter (fun M : BlowupMatching Γ N ↦ M.toMultiweb = m),
        (M.blowupSign cil : R) * M.connectionWeight Φ := by rfl

/-- Edge type `Σ e : Γ.E, Fin (m.mult e)` of the split web associated to a multiweb `m`. -/
abbrev Multiweb.SplitEdge (m : Multiweb Γ N) : Type u := Σ e : Γ.E, Fin (m.mult e)

private noncomputable def sortEquivOfInjKey {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) : Fin n ≃ α := by
  classical
  let S := Finset.univ.image key
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  exact (S.orderIsoOfFin hS).toEquiv.trans (Equiv.ofBijective
    (fun a ↦ (⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩ : S))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩).symm

private lemma sortEquivOfInjKey_strictMono {α β : Type*} [Fintype α] [LinearOrder β] {n : ℕ}
    (hcard : Fintype.card α = n) (key : α → β) (hinj : Function.Injective key) :
    StrictMono (key ∘ sortEquivOfInjKey hcard key hinj) := by
  classical
  intro r₁ r₂ hr; dsimp [sortEquivOfInjKey]
  set S := Finset.univ.image key
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  let ke : α ≃ S := Equiv.ofBijective
    (fun a ↦ ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩
  have hv : ∀ y : S, key (ke.symm y) = y.1 := fun y ↦ congrArg Subtype.val (ke.apply_symm_apply y)
  change key (ke.symm _) < key (ke.symm _); rw [hv, hv]; exact (S.orderIsoOfFin hS).strictMono hr

private lemma card_splitFiber {V : Type*} [DecidableEq V] (m : Multiweb Γ N) (endOf : Γ.E → V)
    (v : V) (hsum : ∑ x : {e : Γ.E // endOf e = v}, m.mult x.1 = N) :
    Fintype.card {p : m.SplitEdge // endOf p.1 = v} = N := by
  let eqv : {p : m.SplitEdge // endOf p.1 = v} ≃ Σ x : {e : Γ.E // endOf e = v}, Fin (m.mult x.1) :=
    ⟨fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩, fun q ↦ ⟨⟨q.1.1, q.2⟩, q.1.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [Fintype.card_congr eqv, Fintype.card_sigma]; simpa using hsum

private lemma splitFiberKey_injective {V : Type*} (m : Multiweb Γ N)
    (endOf : Γ.E → V) {d : ℕ} {v : V} (ordV : Fin d ≃ {e : Γ.E // endOf e = v}) :
    Function.Injective fun p : {p : m.SplitEdge // endOf p.1 = v} ↦
      toLex (ordV.symm ⟨p.1.1, p.2⟩, Fin.castLE (m.mult_le p.1.1) p.1.2) :=
  fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
    cases congrArg Subtype.val (ordV.symm.injective (congrArg (fun q ↦ (ofLex q).1) h))
    exact Subtype.ext (Sigma.ext rfl
      (heq_of_eq (Fin.ext (congrArg (fun q ↦ ((ofLex q).2 : Fin N).val) h))))

private noncomputable def splitFiberOrder {V : Type*} [DecidableEq V] (m : Multiweb Γ N)
    (endOf : Γ.E → V) {d : ℕ} {v : V} (ordV : Fin d ≃ {e : Γ.E // endOf e = v})
    (hsum : ∑ x : {e : Γ.E // endOf e = v}, m.mult x.1 = N) :
    Fin N ≃ {p : m.SplitEdge // endOf p.1 = v} :=
  sortEquivOfInjKey (card_splitFiber m endOf v hsum) _ (splitFiberKey_injective m endOf ordV)

/-- Clockwise linear order `Fin N ≃ {p : m.SplitEdge // Γ.blackEnd p.1 = b}` at `b`. -/
noncomputable def Multiweb.splitBlackOrder (m : Multiweb Γ N) (cil : Ciliation Γ) (b : Γ.B) :
    Fin N ≃ {p : m.SplitEdge // Γ.blackEnd p.1 = b} :=
  splitFiberOrder m Γ.blackEnd (cil.blackOrder b) (m.sum_black b)

/-- Counterclockwise linear order `Fin N ≃ {p : m.SplitEdge // Γ.whiteEnd p.1 = w}` at `w`. -/
noncomputable def Multiweb.splitWhiteOrder (m : Multiweb Γ N) (cil : Ciliation Γ) (w : Γ.W) :
    Fin N ≃ {p : m.SplitEdge // Γ.whiteEnd p.1 = w} :=
  splitFiberOrder m Γ.whiteEnd (cil.whiteOrder w) (m.sum_white w)

/-- Fiberwise permutation induced by `τ : Perm (Fin n)` along vertex fiber equivalences `ord`. -/
def permOfFiberEquiv {E V : Type*} {n : ℕ} (endOf : E → V)
    (ord : ∀ v : V, Fin n ≃ {e : E // endOf e = v}) (τ : Equiv.Perm (Fin n)) : Equiv.Perm E :=
  (sigmaFiberEquiv endOf).permCongr (Equiv.Perm.sigmaCongrRight fun v ↦ (ord v).permCongr τ)

private lemma finRotate_pow_zero {n : ℕ} (hn : 0 < n) :
    ∀ (t : ℕ) (ht : t < n), ((finRotate n ^ t) ⟨0, hn⟩) = ⟨t, ht⟩
  | 0, _ => rfl
  | t + 1, ht => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ', Equiv.Perm.mul_apply,
      finRotate_pow_zero hn t (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ ht))]
    exact finRotate_of_lt (Nat.lt_of_succ_lt_succ ht)

private lemma permOfFiberEquiv_apply_ord {E V : Type*} {n : ℕ} (endOf : E → V)
    (ord : ∀ v : V, Fin n ≃ {e : E // endOf e = v}) (τ : Equiv.Perm (Fin n)) (v : V) (k : Fin n) :
    permOfFiberEquiv endOf ord τ (ord v k).1 = (ord v (τ k)).1 := by
  rcases hx : ord v k with ⟨e, he⟩
  have h1 : (sigmaFiberEquiv endOf).symm e = ⟨v, ord v k⟩ := by
    subst he; simp [hx]
  dsimp [permOfFiberEquiv]; rw [h1]; simp

private lemma isCycleOn_of_semiconj_inj {α β : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    {s : Set α} {t : Set β} (g : α → β) (hg : ∀ x, g (σ x) = τ (g x))
    (ht : t = g '' s) (hcyc : σ.IsCycleOn s) : τ.IsCycleOn t := by
  subst ht
  refine ⟨⟨fun _ ⟨x, hx, h⟩ ↦ h ▸ ⟨σ x, hcyc.1.mapsTo hx, hg x⟩, τ.injective.injOn,
      fun _ ⟨x, hx, h⟩ ↦ ?_⟩,
    fun _ ⟨x, hx, h1⟩ _ ⟨y, hy, h2⟩ ↦ h1 ▸ h2 ▸ (hcyc.2 hx hy).map hg⟩
  obtain ⟨y, hy, rfl⟩ := hcyc.1.surjOn hx
  exact ⟨g y, ⟨y, hy, rfl⟩, h ▸ (hg y).symm⟩

/-- Fiberwise permutation induced by `finRotate n` or its inverse is cyclic on each fiber. -/
lemma isCycleOn_permOfFiberEquiv {E V : Type*} {n : ℕ} (hn : 0 < n) (endOf : E → V)
    (ord : ∀ v : V, Fin n ≃ {e : E // endOf e = v}) (τ : Equiv.Perm (Fin n))
    (hτ : τ = finRotate n ∨ τ = (finRotate n).symm) (v : V) :
    Equiv.Perm.IsCycleOn (permOfFiberEquiv endOf ord τ) (endOf ⁻¹' {v}) := by
  have hfin : (finRotate n).IsCycleOn Set.univ := by
    refine ⟨(finRotate n).bijective.bijOn_univ, fun x _ y _ ↦ ?_⟩
    have h0 : ∀ k : Fin n, ((finRotate n) ^ (k.val : ℤ)) ⟨0, hn⟩ = k := fun k ↦ by
      rw [zpow_natCast]; exact finRotate_pow_zero hn k.val k.2
    refine ⟨(y.val : ℤ) - x.val, ?_⟩
    rw [zpow_sub, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq.mpr (h0 x).symm, h0 y]
  have hτc : τ.IsCycleOn Set.univ :=
    hτ.elim (· ▸ hfin) (fun h ↦ h ▸ Equiv.Perm.isCycleOn_inv.mpr hfin)
  exact isCycleOn_of_semiconj_inj (fun k ↦ (ord v k).1)
    (fun k ↦ (permOfFiberEquiv_apply_ord endOf ord τ v k).symm)
    (Set.ext fun e ↦ ⟨fun he ↦ ⟨(ord v).symm ⟨e, he⟩, Set.mem_univ _,
      congrArg Subtype.val ((ord v).apply_symm_apply ⟨e, he⟩)⟩,
      fun ⟨k, _, hk⟩ ↦ hk ▸ (ord v k).2⟩) hτc

/-- Rank-`N` **split web** associated to a multiweb `m` for `0 < N`. -/
@[expose]
noncomputable def Multiweb.splitWeb (m : Multiweb Γ N) (cil : Ciliation Γ) (hN : 0 < N) :
    BipartiteRibbonGraph.{u} where
  E := m.SplitEdge; B := Γ.B; W := Γ.W
  fintypeE := inferInstance; fintypeB := Γ.fintypeB; fintypeW := Γ.fintypeW
  decidableEqE := inferInstance; decidableEqB := Γ.decidableEqB; decidableEqW := Γ.decidableEqW
  blackEnd p := Γ.blackEnd p.1; whiteEnd p := Γ.whiteEnd p.1
  rotB := permOfFiberEquiv (fun p : m.SplitEdge ↦ Γ.blackEnd p.1) (m.splitBlackOrder cil)
    (finRotate N).symm
  rotW := permOfFiberEquiv (fun p : m.SplitEdge ↦ Γ.whiteEnd p.1) (m.splitWhiteOrder cil)
    (finRotate N)
  blackEnd_surjective b :=
    ⟨(m.splitBlackOrder cil b ⟨0, hN⟩).1, (m.splitBlackOrder cil b ⟨0, hN⟩).2⟩
  whiteEnd_surjective w :=
    ⟨(m.splitWhiteOrder cil w ⟨0, hN⟩).1, (m.splitWhiteOrder cil w ⟨0, hN⟩).2⟩
  isCycleOn_rotB := isCycleOn_permOfFiberEquiv hN _ _ _ (Or.inr rfl)
  isCycleOn_rotW := isCycleOn_permOfFiberEquiv hN _ _ _ (Or.inl rfl)

theorem Multiweb.splitWeb_blackDegree (m : Multiweb Γ N) (cil : Ciliation Γ) (hN : 0 < N)
    (b : (m.splitWeb cil hN).B) : (m.splitWeb cil hN).blackDegree b = N := by
  rw [BipartiteRibbonGraph.blackDegree_def (m.splitWeb cil hN) b]
  exact card_splitFiber m Γ.blackEnd b (m.sum_black b)

theorem Multiweb.splitWeb_whiteDegree (m : Multiweb Γ N) (cil : Ciliation Γ) (hN : 0 < N)
    (w : (m.splitWeb cil hN).W) : (m.splitWeb cil hN).whiteDegree w = N := by
  rw [BipartiteRibbonGraph.whiteDegree_def (m.splitWeb cil hN) w]
  exact card_splitFiber m Γ.whiteEnd w (m.sum_white w)

/-- Induced ciliation on `m.splitWeb cil hN`. -/
noncomputable def Multiweb.splitCiliation (m : Multiweb Γ N) (cil : Ciliation Γ) (hN : 0 < N) :
    Ciliation (m.splitWeb cil hN) where
  firstBlack b := m.splitBlackOrder cil b ⟨0, hN⟩
  firstWhite w := m.splitWhiteOrder cil w ⟨0, hN⟩

/-- Induced connection on `m.splitWeb cil hN` assigning `Φ e` to all split copies of `e`. -/
@[expose]
def Multiweb.splitConnection {R : Type v} (m : Multiweb Γ N) (cil : Ciliation Γ) (hN : 0 < N)
    (Φ : GraphConnection Γ N R) : GraphConnection (m.splitWeb cil hN) N R := fun p ↦ Φ p.1

@[simp]
theorem Multiweb.splitConnection_apply {R : Type v} (m : Multiweb Γ N) (cil : Ciliation Γ)
    (hN : 0 < N) (Φ : GraphConnection Γ N R) (p : (m.splitWeb cil hN).E) :
    m.splitConnection cil hN Φ p = Φ p.1 := by rfl

/-- Unnormalized web trace `tr(web, Φ)` of the `N`-regular split web `m.splitWeb cil hN`. -/
noncomputable def splitWebTrace {R : Type v} [CommRing R] (m : Multiweb Γ N) (hN : 0 < N)
    (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) : R :=
  webTrace (m.splitWeb_blackDegree cil hN) (m.splitWeb_whiteDegree cil hN)
    (m.splitCiliation cil hN) (m.splitConnection cil hN Φ)

theorem splitWebTrace_def {R : Type v} [CommRing R] (m : Multiweb Γ N) (hN : 0 < N)
    (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) :
    splitWebTrace m hN cil Φ =
      webTrace (m.splitWeb_blackDegree cil hN) (m.splitWeb_whiteDegree cil hN)
        (m.splitCiliation cil hN) (m.splitConnection cil hN Φ) := by rfl

/-- Normalized **multiweb trace** `tr(multiweb, Φ) = tr(web, Φ) / ∏_e (m_e)!`. -/
noncomputable def multiwebTrace {K : Type v} [Field K] (m : Multiweb Γ N) (hN : 0 < N)
    (cil : Ciliation Γ) (Φ : GraphConnection Γ N K) : K :=
  splitWebTrace m hN cil Φ / (m.factorialProd : K)

theorem multiwebTrace_def {K : Type v} [Field K] (m : Multiweb Γ N) (hN : 0 < N)
    (cil : Ciliation Γ) (Φ : GraphConnection Γ N K) :
    multiwebTrace m hN cil Φ = splitWebTrace m hN cil Φ / (m.factorialProd : K) := by rfl

private lemma sign_sigmaCongrRight_pi {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)] (F : ∀ a : α, Equiv.Perm (β a)) :
    Equiv.Perm.sign (Equiv.Perm.sigmaCongrRight F) = ∏ a : α, Equiv.Perm.sign (F a) := by
  suffices ∀ (s : Finset α) (G : ∀ a, Equiv.Perm (β a)), (∀ a ∉ s, G a = 1) →
      Equiv.Perm.sign (Equiv.Perm.sigmaCongrRight G) = ∏ a ∈ s, Equiv.Perm.sign (G a) from
    this Finset.univ F fun a ha ↦ absurd (Finset.mem_univ a) ha
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro G hG; rw [show G = 1 from funext fun a ↦ hG a (Finset.notMem_empty a),
      Equiv.Perm.sigmaCongrRight_one, Equiv.Perm.sign_one, Finset.prod_empty]
  | insert a₀ s ha₀ ih =>
    intro G hG
    let G₁ : ∀ a, Equiv.Perm (β a) := Pi.mulSingle a₀ (G a₀)
    let G₂ : ∀ a, Equiv.Perm (β a) := fun a ↦ if a = a₀ then 1 else G a
    have hmul : G₁ * G₂ = G := funext fun a ↦ by
      by_cases h : a = a₀ <;> [subst h; skip] <;> simp [G₁, G₂, *]
    have hG₂ : ∀ a ∉ s, G₂ a = 1 := fun a ha ↦ by
      by_cases h : a = a₀ <;> simp only [G₂, h, ↓reduceIte]
      exact hG a fun hm ↦ (Finset.mem_insert.mp hm).elim h ha
    let f : β a₀ ≃ {p : Σ a : α, β a // p.1 = a₀} :=
      ⟨fun b ↦ ⟨⟨a₀, b⟩, rfl⟩, fun ⟨⟨_, b⟩, h⟩ ↦ h ▸ b, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩
    have hext : Equiv.Perm.sigmaCongrRight G₁ = (G a₀).extendDomain f := Equiv.ext fun ⟨a, b⟩ ↦ by
      by_cases h : a = a₀
      · subst a; change (⟨a₀, G₁ a₀ b⟩ : Σ x : α, β x) = ((G a₀).extendDomain f) (f b)
        rw [Equiv.Perm.extendDomain_apply_image]; simp [f, G₁]
      · rw [Equiv.Perm.extendDomain_apply_not_subtype (G a₀) f (h : ¬ (⟨a, b⟩ : Σ _, _).1 = a₀)]
        simp [G₁, h]
    rw [Finset.prod_insert ha₀]; conv_lhs => rw [← hmul]
    rw [← Equiv.Perm.sigmaCongrRight_mul, Equiv.Perm.sign_mul, hext,
      Equiv.Perm.sign_extendDomain, ih G₂ hG₂]
    exact congrArg (Equiv.Perm.sign (G a₀) * ·)
      (Finset.prod_congr rfl fun a ha ↦ by simp [G₂, ne_of_mem_of_not_mem ha ha₀])

private lemma semiconj_pow_apply {α β : Type*} (g : α → β) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ x, τ (g x) = g (σ x)) (m : ℕ) (x : α) : (τ ^ m) (g x) = g ((σ ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, h]

private lemma order_symm_cast_of_apply {E E' : Type*} {d d' : ℕ} (hd : d = N) (hd' : d' = N)
    (ord : Fin d ≃ E) (ord' : Fin d' ≃ E') (inj : E → E')
    (hord : ∀ k : Fin d, ord' (k.cast (hd.trans hd'.symm)) = inj (ord k)) (x : E) :
    (ord'.symm (inj x)).cast hd' = (ord.symm x).cast hd := by
  have hk := hord (ord.symm x); rw [ord.apply_symm_apply] at hk
  rw [← hk, ord'.symm_apply_apply, Fin.cast_cast]

private lemma eq_of_strictMono_perm {β : Type*} [LinearOrder β] {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {f : Fin n → β}
    (h₁ : StrictMono (f ∘ σ₁)) (h₂ : StrictMono (f ∘ σ₂)) : σ₁ = σ₂ := by
  have hiso : StrictMono.orderIsoOfSurjective (σ₂.symm ∘ σ₁)
      (fun _ _ hr ↦ h₂.lt_iff_lt.mp (by simpa [Function.comp_apply] using h₁ hr))
      (σ₂.symm.surjective.comp σ₁.surjective) = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  exact Equiv.ext fun r ↦ σ₂.symm.injective
    ((congrArg (fun g : Fin n ≃o Fin n ↦ g r) hiso).trans (σ₂.symm_apply_apply r).symm)

private lemma vertexPerm_apply_splitSlot {V : Type*} [DecidableEq V] (m : Multiweb Γ N)
    (endOf : Γ.E → V) {d : ℕ} (v : V) (ordV : Fin d ≃ {e : Γ.E // endOf e = v})
    (hsum : ∑ x : {e : Γ.E // endOf e = v}, m.mult x.1 = N)
    (edgeAt : Fin N → {e : Γ.E // endOf e = v})
    (idxSet : Γ.E → Finset (Fin N)) (hcard_idx : ∀ e, (idxSet e).card = m.mult e)
    (hmem_edge : ∀ (e : Γ.E) (he : endOf e = v) (i : Fin N), i ∈ idxSet e → edgeAt i = ⟨e, he⟩)
    (σV : Equiv.Perm (Fin N))
    (hσV : StrictMono fun r : Fin N ↦ toLex (ordV.symm (edgeAt (σV r)), σV r))
    (e₀ : Γ.E) (he₀ : endOf e₀ = v) (a₀ : Fin (m.mult e₀)) :
    σV ((splitFiberOrder m endOf ordV hsum).symm ⟨⟨e₀, a₀⟩, he₀⟩) =
      (((idxSet e₀).orderIsoOfFin (hcard_idx e₀)) a₀).1 := by
  let sOrd := splitFiberOrder m endOf ordV hsum
  let iso (e : Γ.E) := (idxSet e).orderIsoOfFin (hcard_idx e)
  let cand (r : Fin N) : Fin N := (iso (sOrd r).1.1 (sOrd r).1.2).1
  have hce : ∀ r, edgeAt (cand r) = ⟨(sOrd r).1.1, (sOrd r).2⟩ := fun r ↦
    hmem_edge _ (sOrd r).2 _ (iso _ _).2
  have hinj : Function.Injective cand := fun r₁ r₂ h ↦ sOrd.injective <| by
    have he := congrArg Subtype.val ((hce r₁).symm.trans (h ▸ hce r₂))
    have hh : (iso (sOrd r₁).1.1 (sOrd r₁).1.2).1 = (iso (sOrd r₂).1.1 (sOrd r₂).1.2).1 := h
    rcases hp₁ : sOrd r₁ with ⟨⟨e₁, a₁⟩, _⟩; rcases hp₂ : sOrd r₂ with ⟨⟨e₂, a₂⟩, _⟩
    rw [hp₁, hp₂] at he hh; dsimp only at he hh; subst he
    cases (iso e₁).injective (Subtype.ext hh); rfl
  let σ₀ := Equiv.ofBijective cand (Finite.injective_iff_bijective.mp hinj)
  have hmono₀ : StrictMono fun r : Fin N ↦ toLex (ordV.symm (edgeAt (σ₀ r)), σ₀ r) := by
    intro r₁ r₂ hr
    have hs := sortEquivOfInjKey_strictMono (card_splitFiber m endOf v hsum) _
      (splitFiberKey_injective m endOf ordV) hr
    change toLex (ordV.symm (edgeAt (cand r₁)), cand r₁) <
      toLex (ordV.symm (edgeAt (cand r₂)), cand r₂)
    rw [hce r₁, hce r₂]; rcases Prod.Lex.lt_iff.mp hs with hlt | ⟨heq, hlt_a⟩
    · exact Prod.Lex.lt_iff.mpr (Or.inl hlt)
    · refine Prod.Lex.lt_iff.mpr (Or.inr ⟨heq, ?_⟩)
      have he : (sOrd r₁).1.1 = (sOrd r₂).1.1 := congrArg Subtype.val (ordV.symm.injective heq)
      have hv : (sOrd r₁).1.2.val < (sOrd r₂).1.2.val := Fin.lt_def.mp hlt_a
      rcases hp₁ : sOrd r₁ with ⟨⟨e₁, a₁⟩, _⟩; rcases hp₂ : sOrd r₂ with ⟨⟨e₂, a₂⟩, _⟩
      rw [hp₁, hp₂] at he hv; dsimp only at he hv; subst he
      simp only [ofLex_toLex]; dsimp only [cand]; rw [hp₁, hp₂]
      exact Subtype.coe_lt_coe.mpr ((iso e₁).strictMono (Fin.lt_def.mpr hv))
  rw [eq_of_strictMono_perm (f := fun x ↦ toLex (ordV.symm (edgeAt x), x)) hσV hmono₀]
  change cand (sOrd.symm ⟨⟨e₀, a₀⟩, he₀⟩) = _; dsimp only [cand]; rw [sOrd.apply_symm_apply]

private lemma blowupMatching_eq_of_subset {M₁ M₂ : BlowupMatching Γ N}
    (h : M₁.edges ⊆ M₂.edges) : M₁ = M₂ := by
  have hc : ∀ M : BlowupMatching Γ N, M.edges.card = Fintype.card (Γ.B × Fin N) := fun M ↦ by
    rw [← Fintype.card_coe]; exact Fintype.card_congr M.blackEquivEdges.symm
  exact BlowupMatching.ext (Finset.eq_of_subset_of_card_le h (by rw [hc M₁, hc M₂]))

private lemma splitPos_eq_slot {V : Type*} (m : Multiweb Γ N) (hN : 0 < N) (endOf : Γ.E → V)
    (sOrd : ∀ v : V, Fin N ≃ {p : m.SplitEdge // endOf p.1 = v}) (rot : Equiv.Perm m.SplitEdge)
    (hrot : ∀ v k, rot (sOrd v k).1 = (sOrd v (finRotate N k)).1) {d : ℕ} (v : V) (hd : d = N)
    (ord : Fin d ≃ {p : m.SplitEdge // endOf p.1 = v})
    (hord : ∀ k, (ord k).1 = (rot ^ k.val) (sOrd v ⟨0, hN⟩).1)
    (p : {p : m.SplitEdge // endOf p.1 = v}) :
    (ord.symm p).cast hd = (sOrd v).symm p :=
  order_symm_cast_of_apply rfl hd (sOrd v) ord id (fun k ↦ Subtype.ext <|
    (hord _).trans <| (semiconj_pow_apply (fun r ↦ (sOrd v r).1) (finRotate N) rot
      (hrot v) k.val ⟨0, hN⟩).trans
      (congrArg (fun r ↦ (sOrd v r).1) (finRotate_pow_zero hN _ k.2))) p

private lemma coe_prod_units {ι : Type*} [Fintype ι] (f : ι → ℤˣ) :
    (∏ i : ι, (f i : ℤ)) = ((∏ i : ι, f i : ℤˣ) : ℤ) :=
  (map_prod (Units.coeHom ℤ) f Finset.univ).symm

private lemma mem_blackIndicesAbove_iff {M : BlowupMatching Γ N} {e : Γ.E} {i : Fin N} :
    i ∈ M.blackIndicesAbove e ↔ ∃ p ∈ M.edgePairs e, p.1 = i := by
  rw [M.blackIndicesAbove_def, Finset.mem_image]

private lemma mem_whiteIndicesAbove_iff {M : BlowupMatching Γ N} {e : Γ.E} {j : Fin N} :
    j ∈ M.whiteIndicesAbove e ↔ ∃ p ∈ M.edgePairs e, p.2 = j := by
  rw [M.whiteIndicesAbove_def, Finset.mem_image]

private lemma mem_edgePairs_indicesAboveEquiv (M : BlowupMatching Γ N) (e : Γ.E)
    (idx : M.blackIndicesAbove e) : (idx.1, (M.indicesAboveEquiv e idx).1) ∈ M.edgePairs e := by
  obtain ⟨⟨i, j⟩, hij, hi⟩ := mem_blackIndicesAbove_iff.mp idx.2
  dsimp only at hi; subst hi
  have hb := M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij)
    (rfl : Γ.blackEnd (e, idx.1, j).1 = Γ.blackEnd e) rfl
  rw [BlowupMatching.coe_indicesAboveEquiv_apply,
    show (M.blackEdge (Γ.blackEnd e) idx.1).2.2 = j from congrArg (fun z ↦ z.2.2) hb.symm]
  exact hij

/-- **Unnormalized multiweb blowup expansion**: over any commutative ring `R`,
`splitWebTrace m hN cil Φ = m.factorialProd * blowupMultiwebTrace m cil Φ`. -/
theorem splitWebTrace_eq_factorialProd_mul_blowupMultiwebTrace {R : Type v} [CommRing R]
    (m : Multiweb Γ N) (hN : 0 < N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N R) :
    splitWebTrace m hN cil Φ = (m.factorialProd : R) * blowupMultiwebTrace m cil Φ := by
  classical
  let G := m.splitWeb cil hN
  let sOrdB := m.splitBlackOrder cil; let sOrdW := m.splitWhiteOrder cil
  let slotB (e : Γ.E) (a : Fin (m.mult e)) : Fin N := (sOrdB (Γ.blackEnd e)).symm ⟨⟨e, a⟩, rfl⟩
  let slotW (e : Γ.E) (a : Fin (m.mult e)) : Fin N := (sOrdW (Γ.whiteEnd e)).symm ⟨⟨e, a⟩, rfl⟩
  have hposB : ∀ p : G.E, ((m.splitCiliation cil hN).blackPos p).cast
      (m.splitWeb_blackDegree cil hN (G.blackEnd p)) = slotB p.1 p.2 := fun p ↦ by
    rw [Ciliation.blackPos_def]
    exact splitPos_eq_slot m hN Γ.blackEnd sOrdB G.rotB⁻¹
      (fun b k ↦ by
        change (permOfFiberEquiv _ sOrdB (finRotate N).symm).symm _ = _
        rw [Equiv.symm_apply_eq, permOfFiberEquiv_apply_ord, Equiv.symm_apply_apply])
      _ (m.splitWeb_blackDegree cil hN _) ((m.splitCiliation cil hN).blackOrder (G.blackEnd p))
      ((m.splitCiliation cil hN).blackOrder_apply _) ⟨p, rfl⟩
  have hposW : ∀ p : G.E, ((m.splitCiliation cil hN).whitePos p).cast
      (m.splitWeb_whiteDegree cil hN (G.whiteEnd p)) = slotW p.1 p.2 := fun p ↦ by
    rw [Ciliation.whitePos_def]
    exact splitPos_eq_slot m hN Γ.whiteEnd sOrdW G.rotW
      (fun w k ↦ permOfFiberEquiv_apply_ord _ sOrdW (finRotate N) w k)
      _ (m.splitWeb_whiteDegree cil hN _) ((m.splitCiliation cil hN).whiteOrder (G.whiteEnd p))
      ((m.splitCiliation cil hN).whiteOrder_apply _) ⟨p, rfl⟩
  let eqvF {V : Type u} (endOf : Γ.E → V) (sOrd : ∀ v, Fin N ≃ {p : m.SplitEdge // endOf p.1 = v})
      (v : V) : Fin N ≃ Σ x : {e // endOf e = v}, Fin (m.mult x.1) :=
    (sOrd v).trans ⟨fun p ↦ ⟨⟨p.1.1, p.2⟩, p.1.2⟩, fun q ↦ ⟨⟨q.1.1, q.2⟩, q.1.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  let block {V : Type u} (endOf : Γ.E → V) (sOrd : ∀ v, Fin N ≃ {p : m.SplitEdge // endOf p.1 = v})
      (v : V) (π : ∀ e, Equiv.Perm (Fin (m.mult e))) : Equiv.Perm (Fin N) :=
    (eqvF endOf sOrd v).symm.permCongr (Equiv.Perm.sigmaCongrRight fun x ↦ π x.1)
  have hblock_app : ∀ {V : Type u} (endOf : Γ.E → V)
      (sOrd : ∀ v, Fin N ≃ {p : m.SplitEdge // endOf p.1 = v})
      (π : ∀ e, Equiv.Perm (Fin (m.mult e))) (e : Γ.E) (a : Fin (m.mult e)),
      block endOf sOrd (endOf e) π ((sOrd (endOf e)).symm ⟨⟨e, a⟩, rfl⟩) =
        (sOrd (endOf e)).symm ⟨⟨e, π e a⟩, rfl⟩ := fun endOf sOrd π e a ↦ by
    change (eqvF endOf sOrd (endOf e)).symm
      ((Equiv.Perm.sigmaCongrRight fun x : {e' // endOf e' = endOf e} ↦ π x.1)
        (eqvF endOf sOrd (endOf e) ((sOrd (endOf e)).symm ⟨⟨e, a⟩, rfl⟩))) = _
    have heqv : eqvF endOf sOrd (endOf e) ((sOrd (endOf e)).symm ⟨⟨e, a⟩, rfl⟩) =
        ⟨⟨e, rfl⟩, a⟩ := by
      change (⟨⟨(sOrd _ ((sOrd _).symm ⟨⟨e, a⟩, rfl⟩)).1.1, _⟩,
        (sOrd _ ((sOrd _).symm ⟨⟨e, a⟩, rfl⟩)).1.2⟩ :
        Σ x : {e' // endOf e' = endOf e}, Fin (m.mult x.1)) = ⟨⟨e, rfl⟩, a⟩
      rw [(sOrd (endOf e)).apply_symm_apply]
    rw [heqv]; rfl
  have hm_of {M : BlowupMatching Γ N} (hM : M.toMultiweb = m) (e : Γ.E) :
      M.multiplicity e = m.mult e := by rw [← M.toMultiweb_mult, hM]
  let castEP (M : BlowupMatching Γ N) (hM : M.toMultiweb = m) (e : Γ.E) :
      Equiv.Perm (Fin (m.mult e)) := (finCongr (hm_of hM e)).permCongr (M.sigmaEdgePerm e)
  let buildPerms (M : BlowupMatching Γ N) (hM : M.toMultiweb = m)
      (π : ∀ e, Equiv.Perm (Fin (m.mult e))) :
      (Γ.B → Equiv.Perm (Fin N)) × (Γ.W → Equiv.Perm (Fin N)) :=
    (fun b ↦ M.sigmaBlackPerm cil b * block Γ.blackEnd sOrdB b π,
     fun w ↦ M.sigmaWhitePerm cil w * block Γ.whiteEnd sOrdW w (fun e ↦ castEP M hM e * π e))
  have hiso_cast : ∀ {s : Finset (Fin N)} {d₁ d₂ : ℕ} (h₁ : s.card = d₁) (h₂ : s.card = d₂)
      (hd : d₂ = d₁) (u : Fin d₂), (s.orderIsoOfFin h₂ u).1 = (s.orderIsoOfFin h₁ (u.cast hd)).1 :=
    by rintro s _ _ h₁ h₂ rfl u; rfl
  have hbuild_B : ∀ (M : BlowupMatching Γ N) (hM : M.toMultiweb = m)
      (π : ∀ e, Equiv.Perm (Fin (m.mult e))) (e : Γ.E) (a : Fin (m.mult e)),
      (buildPerms M hM π).1 (Γ.blackEnd e) (slotB e a) =
        (((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e))
          ((π e a).cast (hm_of hM e).symm)).1 := fun M hM π e a ↦ by
    change M.sigmaBlackPerm cil _ (block Γ.blackEnd sOrdB _ π (slotB e a)) = _
    rw [hblock_app Γ.blackEnd sOrdB π e a]
    exact (vertexPerm_apply_splitSlot m Γ.blackEnd (Γ.blackEnd e) (cil.blackOrder _) (m.sum_black _)
      (fun i ↦ ⟨(M.blackEdge _ i).1, M.blackEnd_blackEdge _ i⟩) M.blackIndicesAbove
      (fun e' ↦ (M.card_blackIndicesAbove e').trans (hm_of hM e'))
      (fun e' he' i hi ↦ by
        obtain ⟨_, hij, rfl⟩ := mem_blackIndicesAbove_iff.mp hi
        exact Subtype.ext (congrArg Prod.fst
          (M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij) he' rfl)).symm)
      (M.sigmaBlackPerm cil _)
      (by simpa only [BlowupMatching.blackSlot_def] using M.sigmaBlackPerm_strictMono cil _)
      e rfl (π e a)).trans (hiso_cast (M.card_blackIndicesAbove e) _ (hm_of hM e).symm (π e a))
  have hbuild_W : ∀ (M : BlowupMatching Γ N) (hM : M.toMultiweb = m)
      (π : ∀ e, Equiv.Perm (Fin (m.mult e))) (e : Γ.E) (a : Fin (m.mult e)),
      (buildPerms M hM π).2 (Γ.whiteEnd e) (slotW e a) =
        (M.indicesAboveEquiv e (((M.blackIndicesAbove e).orderIsoOfFin
          (M.card_blackIndicesAbove e)) ((π e a).cast (hm_of hM e).symm))).1 := fun M hM π e a ↦ by
    let τ e' := castEP M hM e' * π e'
    change M.sigmaWhitePerm cil _ (block Γ.whiteEnd sOrdW _ τ (slotW e a)) = _
    rw [hblock_app Γ.whiteEnd sOrdW τ e a]
    have h := (vertexPerm_apply_splitSlot m Γ.whiteEnd (Γ.whiteEnd e) (cil.whiteOrder _)
      (m.sum_white _) (fun j ↦ ⟨(M.whiteEdge _ j).1, M.whiteEnd_whiteEdge _ j⟩) M.whiteIndicesAbove
      (fun e' ↦ (M.card_whiteIndicesAbove e').trans (hm_of hM e'))
      (fun e' he' j hj ↦ by
        obtain ⟨_, hij, rfl⟩ := mem_whiteIndicesAbove_iff.mp hj
        exact Subtype.ext (congrArg Prod.fst
          (M.eq_whiteEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij) he' rfl)).symm)
      (M.sigmaWhitePerm cil _)
      (by simpa only [BlowupMatching.whiteSlot_def] using M.sigmaWhitePerm_strictMono cil _)
      e rfl (τ e a)).trans (hiso_cast (M.card_whiteIndicesAbove e) _ (hm_of hM e).symm (τ e a))
    have hc : (τ e a).cast (hm_of hM e).symm = M.sigmaEdgePerm e ((π e a).cast (hm_of hM e).symm) :=
      by dsimp [τ, castEP]; simp
    refine h.trans ?_; rw [hc, M.sigmaEdgePerm_def]
    exact congrArg Subtype.val (((M.whiteIndicesAbove e).orderIsoOfFin _).apply_symm_apply _)
  have hexU_split : ∀ {V : Type u} (endOf : Γ.E → V)
      (sOrd : ∀ v, Fin N ≃ {p : m.SplitEdge // endOf p.1 = v}) (σV : V → Equiv.Perm (Fin N))
      (edgeOf : m.SplitEdge → BlowupEdge Γ N) (proj : BlowupEdge Γ N → Fin N)
      (h1 : ∀ p, (edgeOf p).1 = p.1)
      (hp : ∀ p, proj (edgeOf p) = σV (endOf p.1) ((sOrd (endOf p.1)).symm ⟨p, rfl⟩))
      (v : V) (i : Fin N),
      ∃! x, x ∈ Finset.univ.image edgeOf ∧ endOf x.1 = v ∧ proj x = i := by
    intro V endOf sOrd σV edgeOf proj h1 hp v i
    let q := sOrd v ((σV v).symm i)
    have hq : ∀ (p : m.SplitEdge) (hpv : endOf p.1 = v),
        proj (edgeOf p) = σV v ((sOrd v).symm ⟨p, hpv⟩) := fun p hpv ↦ by subst hpv; exact hp p
    refine ⟨edgeOf q.1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (congrArg endOf (h1 q.1)).trans q.2,
      by rw [hq q.1 q.2, (sOrd v).symm_apply_apply, Equiv.apply_symm_apply]⟩, ?_⟩
    rintro x ⟨hx, hvx, hix⟩; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
    rw [h1 p] at hvx
    have hpq : (⟨p, hvx⟩ : {y : m.SplitEdge // endOf y.1 = v}) = q := (sOrd v).symm.injective <| by
      rw [show q = sOrd v ((σV v).symm i) from rfl, (sOrd v).symm_apply_apply]
      exact (σV v).injective (by rw [Equiv.apply_symm_apply, ← hix, hq p hvx])
    exact congrArg (fun z : {y : m.SplitEdge // _} ↦ edgeOf z.1) hpq
  have hbij : ∃ eB : ({M : BlowupMatching Γ N // M.toMultiweb = m} ×
        (∀ e, Equiv.Perm (Fin (m.mult e)))) ≃
        (Γ.B → Equiv.Perm (Fin N)) × (Γ.W → Equiv.Perm (Fin N)),
      ∀ x, eB x = buildPerms x.1.1 x.1.2 x.2 := by
    refine ⟨Equiv.ofBijective (fun x ↦ buildPerms x.1.1 x.1.2 x.2) ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · rintro ⟨⟨M₁, hM₁⟩, π₁⟩ ⟨⟨M₂, hM₂⟩, π₂⟩ h
      dsimp only at h
      have hM_eq : M₁ = M₂ := blowupMatching_eq_of_subset fun ⟨e, i, j⟩ hx ↦ by
        let bi : M₁.blackIndicesAbove e :=
          ⟨i, mem_blackIndicesAbove_iff.mpr ⟨(i, j), BlowupMatching.mem_edgePairs.mpr hx, rfl⟩⟩
        let a := (π₁ e).symm ((((M₁.blackIndicesAbove e).orderIsoOfFin
          (M₁.card_blackIndicesAbove e)).symm bi).cast (hm_of hM₁ e))
        have hB1 : (buildPerms M₁ hM₁ π₁).1 (Γ.blackEnd e) (slotB e a) = i := by
          rw [hbuild_B M₁ hM₁ π₁ e a]; simp [a, bi]
        have hW1 : (buildPerms M₁ hM₁ π₁).2 (Γ.whiteEnd e) (slotW e a) = j := by
          rw [hbuild_W M₁ hM₁ π₁ e a, BlowupMatching.coe_indicesAboveEquiv_apply]
          have hbi : (((M₁.blackIndicesAbove e).orderIsoOfFin (M₁.card_blackIndicesAbove e))
              ((π₁ e a).cast (hm_of hM₁ e).symm)).1 = i := by simp [a, bi]
          rw [hbi]; exact congrArg (fun z ↦ z.2.2) (M₁.eq_blackEdge_of_mem hx rfl rfl).symm
        rw [← hB1, ← hW1, h, hbuild_B M₂ hM₂ π₂ e a, hbuild_W M₂ hM₂ π₂ e a]
        exact BlowupMatching.mem_edgePairs.mp (mem_edgePairs_indicesAboveEquiv M₂ e
          (((M₂.blackIndicesAbove e).orderIsoOfFin (M₂.card_blackIndicesAbove e))
            ((π₂ e a).cast (hm_of hM₂ e).symm)))
      subst hM_eq
      refine Prod.ext rfl (funext fun e ↦ Equiv.ext fun a ↦ ?_)
      have hv := congrArg (fun p ↦ p.1 (Γ.blackEnd e) (slotB e a)) h
      rw [hbuild_B M₁ hM₁ π₁ e a, hbuild_B M₁ hM₁ π₂ e a] at hv
      have hc := ((M₁.blackIndicesAbove e).orderIsoOfFin _).injective (Subtype.ext hv)
      exact Fin.ext (by simpa using congrArg Fin.val hc)
    · rintro ⟨σB, σW⟩
      let edgeOf (p : m.SplitEdge) : BlowupEdge Γ N :=
        (p.1, σB (Γ.blackEnd p.1) (slotB p.1 p.2), σW (Γ.whiteEnd p.1) (slotW p.1 p.2))
      let M : BlowupMatching Γ N :=
        { edges := Finset.univ.image edgeOf
          existsUnique_black := hexU_split Γ.blackEnd sOrdB σB edgeOf (fun z ↦ z.2.1)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
          existsUnique_white := hexU_split Γ.whiteEnd sOrdW σW edgeOf (fun z ↦ z.2.2)
            (fun _ ↦ rfl) (fun _ ↦ rfl) }
      have hpairs : ∀ e, M.edgePairs e = Finset.univ.image fun a : Fin (m.mult e) ↦
          (σB (Γ.blackEnd e) (slotB e a), σW (Γ.whiteEnd e) (slotW e a)) := fun e ↦ by
        ext ⟨i, j⟩; simp only [BlowupMatching.mem_edgePairs, M, Finset.mem_image, Finset.mem_univ,
          true_and, edgeOf]
        exact ⟨fun ⟨⟨_, a⟩, h⟩ ↦ by cases congrArg Prod.fst h; exact ⟨a, Prod.ext
          (congrArg (fun z ↦ z.2.1) h) (congrArg (fun z ↦ z.2.2) h)⟩,
          fun ⟨a, h⟩ ↦ ⟨⟨e, a⟩, Prod.ext rfl
            (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h))⟩⟩
      have hslotB_inj : ∀ e, Function.Injective (fun a ↦ σB (Γ.blackEnd e) (slotB e a)) :=
        fun e _ _ h ↦ eq_of_heq
          (Sigma.mk.inj (congrArg Subtype.val ((sOrdB _).symm.injective ((σB _).injective h)))).2
      have hM : M.toMultiweb = m := Multiweb.ext <| funext fun e ↦ by
        rw [M.toMultiweb_mult, M.multiplicity_def, hpairs e,
          Finset.card_image_of_injective _ (fun _ _ h ↦ hslotB_inj e (congrArg Prod.fst h)),
          Finset.card_fin]
      let π (e : Γ.E) : Equiv.Perm (Fin (m.mult e)) :=
        (Equiv.ofBijective (fun a : Fin (m.mult e) ↦ (⟨σB (Γ.blackEnd e) (slotB e a),
            mem_blackIndicesAbove_iff.mpr
              ⟨_, hpairs e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a), rfl⟩⟩ :
            M.blackIndicesAbove e))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun _ _ h ↦ hslotB_inj e (congrArg Subtype.val h), by
              rw [Fintype.card_fin, Fintype.card_coe, M.card_blackIndicesAbove, hm_of hM e]⟩)).trans
          (((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)).toEquiv.symm.trans
            (finCongr (hm_of hM e)))
      have hπ : ∀ e a, (((M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e))
          ((π e a).cast (hm_of hM e).symm)).1 = σB (Γ.blackEnd e) (slotB e a) := fun e a ↦
        congrArg Subtype.val (((M.blackIndicesAbove e).orderIsoOfFin _).apply_symm_apply _)
      refine ⟨(⟨M, hM⟩, π), Prod.ext (funext fun b ↦ Equiv.ext fun r ↦ ?_)
          (funext fun w ↦ Equiv.ext fun r ↦ ?_)⟩
      · rcases hp : sOrdB b r with ⟨⟨e, a⟩, hb⟩; dsimp at hb; subst hb
        have hsr : slotB e a = r := by
          dsimp [slotB]; rw [show (⟨⟨e, a⟩, rfl⟩ : {y : m.SplitEdge // Γ.blackEnd y.1 = _}) =
            sOrdB _ r from hp.symm, (sOrdB _).symm_apply_apply]
        rw [← hsr, hbuild_B M hM π e a, hπ e a]
      · rcases hp : sOrdW w r with ⟨⟨e, a⟩, hw⟩; dsimp at hw; subst hw
        have hsr : slotW e a = r := by
          dsimp [slotW]; rw [show (⟨⟨e, a⟩, rfl⟩ : {y : m.SplitEdge // Γ.whiteEnd y.1 = _}) =
            sOrdW _ r from hp.symm, (sOrdW _).symm_apply_apply]
        rw [← hsr, hbuild_W M hM π e a, BlowupMatching.coe_indicesAboveEquiv_apply, hπ e a]
        exact congrArg (fun z ↦ z.2.2) (M.eq_blackEdge_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨e, a⟩ : m.SplitEdge))) rfl rfl).symm
  obtain ⟨eB, heB⟩ := hbij
  have hsum_eq : splitWebTrace m hN cil Φ =
      ∑ σB : Γ.B → Equiv.Perm (Fin N), ∑ σW : Γ.W → Equiv.Perm (Fin N),
        (∏ b : Γ.B, ((Equiv.Perm.sign (σB b) : ℤ) : R)) *
          (∏ w : Γ.W, ((Equiv.Perm.sign (σW w) : ℤ) : R)) *
          ∏ p : m.SplitEdge, Φ p.1 (σB (Γ.blackEnd p.1) (slotB p.1 p.2))
            (σW (Γ.whiteEnd p.1) (slotW p.1 p.2)) := by
    rw [splitWebTrace_def, webTrace_eq_sum]
    exact Finset.sum_congr rfl fun σB _ ↦ Finset.sum_congr rfl fun σW _ ↦
      congrArg (_ * ·) (Finset.prod_congr rfl fun p _ ↦
        congrArg₂ (Φ p.1) (congrArg (σB _) (hposB p)) (congrArg (σW _) (hposW p)))
  rw [hsum_eq, ← Fintype.sum_prod_type', ← eB.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (M : {M : BlowupMatching Γ N // M.toMultiweb = m})
      (π : ∀ e, Equiv.Perm (Fin (m.mult e))),
      (∏ b, ((Equiv.Perm.sign ((eB (M, π)).1 b) : ℤ) : R)) *
        (∏ w, ((Equiv.Perm.sign ((eB (M, π)).2 w) : ℤ) : R)) *
        (∏ p : m.SplitEdge, Φ p.1 ((eB (M, π)).1 (Γ.blackEnd p.1) (slotB p.1 p.2))
          ((eB (M, π)).2 (Γ.whiteEnd p.1) (slotW p.1 p.2))) =
      (M.1.blowupSign cil : R) * M.1.connectionWeight Φ := fun ⟨M, hM⟩ π ↦ by
    rw [heB]
    have hsign_block : ∀ {V : Type u} [Fintype V] [DecidableEq V] (endOf : Γ.E → V)
        (sOrd : ∀ v, Fin N ≃ {p : m.SplitEdge // endOf p.1 = v})
        (τ : ∀ e, Equiv.Perm (Fin (m.mult e))),
        (∏ v, Equiv.Perm.sign (block endOf sOrd v τ)) = ∏ e, Equiv.Perm.sign (τ e) := by
      intro V _ _ endOf sOrd τ
      refine (Finset.prod_congr rfl fun v _ ↦ ?_).trans
        ((Fintype.prod_sigma (f := fun x : Σ v : V, {e // endOf e = v} ↦
          Equiv.Perm.sign (τ x.2.1))).symm.trans ?_)
      · dsimp [block]; rw [Equiv.Perm.sign_permCongr, sign_sigmaCongrRight_pi]
      · exact Fintype.prod_equiv (sigmaFiberEquiv endOf) _
          (fun e ↦ Equiv.Perm.sign (τ e)) fun x ↦ by
            generalize he : sigmaFiberEquiv endOf x = y
            rw [sigmaFiberEquiv_apply] at he; subst y; rfl
    have hsign : (∏ b, ((Equiv.Perm.sign ((buildPerms M hM π).1 b) : ℤ) : R)) *
        (∏ w, ((Equiv.Perm.sign ((buildPerms M hM π).2 w) : ℤ) : R)) = (M.blowupSign cil : R) := by
      rw [← Int.cast_prod, ← Int.cast_prod, ← Int.cast_mul]; congr 1
      rw [coe_prod_units, coe_prod_units, ← Units.val_mul, M.blowupSign_def, M.blowupSignUnits_def]
      congr 1
      simp only [buildPerms, Equiv.Perm.sign_mul, Finset.prod_mul_distrib, hsign_block,
        show ∀ e, Equiv.Perm.sign (castEP M hM e) = Equiv.Perm.sign (M.sigmaEdgePerm e) from
          fun _ ↦ Equiv.Perm.sign_permCongr _ _]
      have hsq : (∏ e, Equiv.Perm.sign (π e)) * (∏ e, Equiv.Perm.sign (π e)) = 1 := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun _ _ ↦ Int.units_mul_self _
      calc _ = ((∏ e, Equiv.Perm.sign (M.sigmaEdgePerm e)) *
          (∏ b, Equiv.Perm.sign (M.sigmaBlackPerm cil b)) *
          (∏ w, Equiv.Perm.sign (M.sigmaWhitePerm cil w))) *
          ((∏ e, Equiv.Perm.sign (π e)) * (∏ e, Equiv.Perm.sign (π e))) := by ac_rfl
        _ = _ := by rw [hsq, mul_one]
    have hwt : (∏ p : m.SplitEdge, Φ p.1 ((buildPerms M hM π).1 (Γ.blackEnd p.1) (slotB p.1 p.2))
          ((buildPerms M hM π).2 (Γ.whiteEnd p.1) (slotW p.1 p.2))) = M.connectionWeight Φ := by
      rw [Fintype.prod_sigma, M.connectionWeight_def]
      have hfib : M.edges = Finset.univ.biUnion fun e : Γ.E ↦
          (M.edgePairs e).map ⟨fun ij ↦ (e, ij.1, ij.2),
            fun _ _ h ↦ Prod.ext (congrArg (fun z ↦ z.2.1) h) (congrArg (fun z ↦ z.2.2) h)⟩ := by
        ext ⟨e, i, j⟩; simp [BlowupMatching.mem_edgePairs]
      rw [hfib, Finset.prod_biUnion]
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [Finset.prod_map]
        let isoB := (M.blackIndicesAbove e).orderIsoOfFin (M.card_blackIndicesAbove e)
        let st := (π e).trans (finCongr (hm_of hM e).symm)
        simp_rw [hbuild_B M hM π e, hbuild_W M hM π e]
        change (∏ a, Φ e (isoB (st a)).1 (M.indicesAboveEquiv e (isoB (st a))).1) = _
        rw [Equiv.prod_comp st (fun r ↦ Φ e (isoB r).1 (M.indicesAboveEquiv e (isoB r)).1)]
        refine Finset.prod_bij (fun r _ ↦ ((isoB r).1, (M.indicesAboveEquiv e (isoB r)).1))
          (fun r _ ↦ mem_edgePairs_indicesAboveEquiv M e (isoB r))
          (fun _ _ _ _ h ↦ isoB.injective (Subtype.ext (congrArg Prod.fst h))) (fun ij hij ↦ ?_)
          (fun _ _ ↦ rfl)
        let bi : M.blackIndicesAbove e := ⟨ij.1, mem_blackIndicesAbove_iff.mpr ⟨ij, hij, rfl⟩⟩
        have hbi : (isoB (isoB.symm bi)).1 = ij.1 := congrArg Subtype.val (isoB.apply_symm_apply bi)
        refine ⟨isoB.symm bi, Finset.mem_univ _, Prod.ext hbi ?_⟩
        rw [BlowupMatching.coe_indicesAboveEquiv_apply]
        exact congrArg (fun z ↦ z.2.2)
          (M.eq_blackEdge_of_mem (BlowupMatching.mem_edgePairs.mp hij) rfl hbi.symm).symm
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
          let ⟨_, _, h₁⟩ := Finset.mem_map.mp hx₁; let ⟨_, _, h₂⟩ := Finset.mem_map.mp hx₂
          hne ((congrArg Prod.fst h₁).trans (congrArg Prod.fst h₂).symm)
    rw [hsign, hwt]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcf : Fintype.card (∀ e, Equiv.Perm (Fin (m.mult e))) = m.factorialProd := by
    rw [Fintype.card_pi, m.factorialProd_def]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.card_perm, Fintype.card_fin]
  rw [hcf]; simp_rw [nsmul_eq_mul]
  rw [← Finset.mul_sum, blowupMultiwebTrace_def,
    Finset.sum_subtype (Finset.univ.filter fun M : BlowupMatching Γ N ↦ M.toMultiweb = m)
      (p := fun M ↦ M.toMultiweb = m) (fun _ ↦ by simp)
      (fun M ↦ (M.blowupSign cil : R) * M.connectionWeight Φ)]

/-- **Multiweb trace equals blowup matching sum** (Eq. (10) = Eq. (11),
`main.tex:294`). -/
theorem multiwebTrace_eq_blowupMultiwebTrace {K : Type v} [Field K] [CharZero K]
    (m : Multiweb Γ N) (hN : 0 < N) (cil : Ciliation Γ) (Φ : GraphConnection Γ N K) :
    multiwebTrace m hN cil Φ = blowupMultiwebTrace m cil Φ := by
  rw [multiwebTrace_def m hN cil Φ, splitWebTrace_eq_factorialProd_mul_blowupMultiwebTrace,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr m.factorialProd_pos.ne')]

end MultiwebSplitTrace

end Papers.arxiv_2408_12066
end
