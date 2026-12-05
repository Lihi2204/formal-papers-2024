module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingzhong Xu, "On Oliver's $p$-group
   conjecture for Sylow subgroups of unitary groups", arXiv:2412.02195 (v1),
   https://arxiv.org/abs/2412.02195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.OliverSubgroup
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2412_02195.FlipTranspose
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import PaperLib.NumberTheory.Cyclotomic.LiftingExponent
import Mathlib.Data.Nat.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Trace.Basic

/-!
# Coprime-Characteristic Sylow Subgroups of Unitary Groups and Oliver's Conjecture

This module formalizes the coprime-characteristic case of Theorem 1.2 of Xingzhong Xu,
*On Oliver's $p$-group conjecture for Sylow subgroups of unitary groups* (`arXiv:2412.02195v1`),
under standard Lean axioms:

1. **Iterated cyclic wreath towers**: for a prime $p$ and $r, j \in \mathbb{N}$, we define
   `CyclicWreathTower p r j` ($C_{p^r} \wr_r C_p \wr_r \cdots \wr_r C_p$ with $j$ wreath factors
   of $C_p$) and prove by induction using `Subgroup.thompsonSubgroup_regularWreathProduct_zmod`
   (Green–Héthelyi–Mazza 2011, Lemma 5.4) that for odd primes $p$, the Thompson subgroup of any
   finite direct product of cyclic wreath towers is elementary abelian.
2. **Sylow $p$-subgroups of permutation wreath products**: for a finite cyclic group $C$ and an
   odd prime $p$, we embed finite direct products of `CyclicWreathTower p r j` into
   `TauCeti.WreathProduct C (Fin k)` ($C \wr S_k$) with matching $p$-adic valuation, proving that
   every Sylow $p$-subgroup of $C \wr S_k$ has elementary abelian Thompson subgroup.
3. **Weir's block decomposition for finite unitary groups** (Weir 1955, p. 532): for $p \ge 5$
   prime, $q = p_0^f$ ($p_0$ prime, $f \ne 0$, $p \ne p_0$), and $d = \mathrm{ord}_p(q)$, we build
   orthonormal bases of finite Hermitian spaces over $\mathbb{F}_{q^2}$ to embed either
   $U_1(q^e) \wr S_{\lfloor n/e \rfloor}$ ($e = d/2$ odd) or
   $\mathbb{F}_{q^{d'}}^\times \wr S_{\lfloor n/d' \rfloor}$ ($d' \in \{d, 2d\}$ even) into
   `Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2))` with identical $p$-adic valuation via
   Lifting the Exponent, concluding $J(S)$ is elementary abelian and $J(S) \le \mathfrak{X}(S)$.
-/

@[expose] public section

namespace Papers.arxiv_2412_02195

open scoped Papers.arxiv_2412_02195 Matrix
open Module

/-! ### 1. Iterated Cyclic Wreath Towers $C_{p^r} \wr_r C_p \wr_r \cdots \wr_r C_p$ -/

section CyclicWreathTower

/-- The $j$-fold iterated regular wreath product $C_{p^r} \wr_r C_p \wr_r \cdots \wr_r C_p$,
defined recursively by `CyclicWreathTower p r 0 = Multiplicative (ZMod (p ^ r))` and
`CyclicWreathTower p r (j + 1) = CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p)`. -/
def CyclicWreathTower (p r : ℕ) : ℕ → Type
  | 0 => Multiplicative (ZMod (p ^ r))
  | j + 1 => CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p)

/-- Base case `j = 0` for `CyclicWreathTower`. -/
@[simp]
theorem cyclicWreathTower_zero (p r : ℕ) :
    CyclicWreathTower p r 0 = Multiplicative (ZMod (p ^ r)) := rfl

/-- Successor step `j + 1` for `CyclicWreathTower`. -/
@[simp]
theorem cyclicWreathTower_succ (p r j : ℕ) :
    CyclicWreathTower p r (j + 1) = CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p) := rfl

/-- Group structure on `CyclicWreathTower p r j`. -/
instance instGroupCyclicWreathTower (p r j : ℕ) : Group (CyclicWreathTower p r j) := by
  induction j with
  | zero => exact (inferInstance : Group (Multiplicative (ZMod (p ^ r))))
  | succ j ih => exact (inferInstance : Group (CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p)))

/-- Finiteness of `CyclicWreathTower p r j`. -/
instance instFiniteCyclicWreathTower (p r j : ℕ) [Fact p.Prime] :
    Finite (CyclicWreathTower p r j) := by
  induction j with
  | zero =>
      have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
      exact (inferInstance : Finite (Multiplicative (ZMod (p ^ r))))
  | succ j ih => exact (inferInstance : Finite (CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p)))

/-- Exact cardinality of `CyclicWreathTower p r j` for prime $p$. -/
theorem natCard_cyclicWreathTower (p r j : ℕ) [Fact p.Prime] :
    Nat.card (CyclicWreathTower p r j) = p ^ (r * p ^ j + padicValNat p (p ^ j).factorial) := by
  have hp : p.Prime := Fact.out
  have hval1 : padicValNat p 1 = 0 := by rw [Nat.padicValNat_def]; simp
  have hleg : ∀ m : ℕ, padicValNat p (p ^ m).factorial * p + 1 =
      padicValNat p (p ^ m).factorial + p ^ m := by
    intro m
    induction m with
    | zero => simp [hval1]
    | succ m ih =>
        have hfact : padicValNat p (p ^ (m + 1)).factorial =
            padicValNat p (p ^ m).factorial + p ^ m := by
          rw [pow_succ', Nat.padicValNat_def, Nat.padicValNat_def, multiplicity_factorial_mul]
        rw [hfact, add_mul, show padicValNat p (p ^ m).factorial * p + p ^ m * p + 1 =
          (padicValNat p (p ^ m).factorial * p + 1) + p ^ m * p by ring, ih, pow_succ]
  induction j with
  | zero =>
      have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
      change Nat.card (Multiplicative (ZMod (p ^ r))) = _; simp [hval1]
  | succ j ih =>
      have hcard_q : Nat.card (Multiplicative (ZMod p)) = p := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      change Nat.card (CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p)) = _
      rw [RegularWreathProduct.card, ih, hcard_q, ← pow_mul, ← pow_succ]
      congr 1
      have hmul : r * p ^ (j + 1) = (r * p ^ j) * p := by rw [pow_succ]; ring
      rw [add_mul, ← hmul, add_assoc, hleg j]
      simp only [Nat.padicValNat_def]
      rw [pow_succ', multiplicity_factorial_mul]

/-- Every `CyclicWreathTower p r j` is a finite $p$-group when $p$ is prime. -/
theorem isPGroup_cyclicWreathTower (p r j : ℕ) [Fact p.Prime] :
    IsPGroup p (CyclicWreathTower p r j) :=
  IsPGroup.of_card (natCard_cyclicWreathTower p r j)

/-- **Green–Héthelyi–Mazza (2011), Lemma 5.4 (iterated)**: for an odd prime $p$, the Thompson
subgroup $J(T)$ of `CyclicWreathTower p r j` is elementary abelian. -/
theorem thompsonSubgroup_isElemAbelian_cyclicWreathTower (p r j : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) :
    (Subgroup.thompsonSubgroup p (CyclicWreathTower p r j)).IsElemAbelian p := by
  induction j with
  | zero =>
      have : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
      have hcyc : IsCyclic (CyclicWreathTower p r 0) :=
        (inferInstance : IsCyclic (Multiplicative (ZMod (p ^ r))))
      exact Subgroup.thompsonSubgroup_isElemAbelian_of_isCyclic p _
        (isPGroup_cyclicWreathTower p r 0)
  | succ j ih =>
      change (Subgroup.thompsonSubgroup p
        (CyclicWreathTower p r j ≀ᵣ Multiplicative (ZMod p))).IsElemAbelian p
      exact Subgroup.thompsonSubgroup_regularWreathProduct_zmod hp_odd
        (isPGroup_cyclicWreathTower p r j) ih

private theorem thompsonSubgroup_isElemAbelian_fin_cyclicWreathTower (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) (m : ℕ) (r j : Fin m → ℕ) :
    (Subgroup.thompsonSubgroup p ((i : Fin m) → CyclicWreathTower p (r i) (j i))).IsElemAbelian
      p := by
  induction m with
  | zero =>
      have hsub : Subsingleton ((i : Fin 0) → CyclicWreathTower p (r i) (j i)) :=
        ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
      have hbot : Subgroup.thompsonSubgroup p ((i : Fin 0) → CyclicWreathTower p (r i) (j i)) = ⊥ :=
        Subsingleton.elim _ _
      rw [hbot]; exact Subgroup.isElemAbelian_bot p _
  | succ m ih =>
      let T : Fin (m + 1) → Type := fun i ↦ CyclicWreathTower p (r i) (j i)
      let e : ((i : Fin (m + 1)) → T i) ≃* T 0 × ((i : Fin m) → T i.succ) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun fg ↦ Fin.cons fg.1 fg.2
          left_inv := fun f ↦ Fin.cons_self_tail f
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      have hprod : (Subgroup.thompsonSubgroup p (T 0 × ((i : Fin m) → T i.succ))).IsElemAbelian p :=
        (thompsonSubgroup_isElemAbelian_cyclicWreathTower p (r 0) (j 0)
          hp_odd).thompsonSubgroup_prod (ih (fun i ↦ r i.succ) (fun i ↦ j i.succ))
      have hmap := hprod.map e.symm.toMonoidHom
      rw [Subgroup.map_equiv_thompsonSubgroup] at hmap; exact hmap

/-- For an odd prime $p$ and any finite family of cyclic wreath towers, the Thompson subgroup of
their direct product is elementary abelian. -/
theorem thompsonSubgroup_isElemAbelian_pi_cyclicWreathTower (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) {ι : Type*} [Finite ι] (r j : ι → ℕ) :
    (Subgroup.thompsonSubgroup p ((i : ι) → CyclicWreathTower p (r i) (j i))).IsElemAbelian p := by
  let equivFin : ι ≃ Fin (Nat.card ι) := Finite.equivFin ι
  let e : ((i : ι) → CyclicWreathTower p (r i) (j i)) ≃*
      ((k : Fin (Nat.card ι)) → CyclicWreathTower p (r (equivFin.symm k))
        (j (equivFin.symm k))) :=
    { toEquiv := Equiv.piCongrLeft' (fun i ↦ CyclicWreathTower p (r i) (j i)) equivFin
      map_mul' := fun _ _ ↦ rfl }
  have hfin := thompsonSubgroup_isElemAbelian_fin_cyclicWreathTower p hp_odd (Nat.card ι)
    (fun k ↦ r (equivFin.symm k)) (fun k ↦ j (equivFin.symm k))
  have hmap := hfin.map e.symm.toMonoidHom
  rw [Subgroup.map_equiv_thompsonSubgroup] at hmap; exact hmap

/-- If a finite group $G$ admits an injective homomorphism from a finite product of cyclic wreath
towers whose order equals $p^{v_p(|G|)}$, then every Sylow $p$-subgroup of $G$ has elementary
abelian Thompson subgroup (for odd prime $p$). -/
theorem isElemAbelian_thompsonSubgroup_sylow_of_inj_pi_tower
    {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) {G : Type*} [Group G] [Finite G]
    {ι : Type*} [Finite ι] {r j : ι → ℕ}
    (φ : ((i : ι) → CyclicWreathTower p (r i) (j i)) →* G) (hφ : Function.Injective φ)
    (hcard : Nat.card ((i : ι) → CyclicWreathTower p (r i) (j i)) =
      p ^ padicValNat p (Nat.card G)) (S : Sylow p G) :
    (Subgroup.thompsonSubgroup p S).IsElemAbelian p := by
  have hp : p.Prime := Fact.out
  have hrange_card : Nat.card φ.range = p ^ (Nat.card G).factorization p := by
    rw [Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv.symm, hcard, Nat.factorization_def _ hp,
      Nat.padicValNat_def]
  let P₀ : Sylow p G := Sylow.ofCard φ.range hrange_card
  let e : S ≃* ((i : ι) → CyclicWreathTower p (r i) (j i)) :=
    (S.equiv P₀).trans (MonoidHom.ofInjective hφ).symm
  have hdom := thompsonSubgroup_isElemAbelian_pi_cyclicWreathTower p hp_odd r j
  have hmap := hdom.map e.symm.toMonoidHom
  rw [Subgroup.map_equiv_thompsonSubgroup] at hmap; exact hmap

end CyclicWreathTower

/-! ### 2. Embedding Cyclic Wreath Towers into Permutation Wreath Products $C \wr S_k$ -/

section PermutationWreathEmbedding

/-- Canonical injective homomorphism `D ≀ᵣ Q →* TauCeti.WreathProduct D Q` sending the right
coordinate through the left regular permutation representation of `Q`. -/
def regularToWreathProductHom (D Q : Type*) [Group D] [Group Q] :
    (D ≀ᵣ Q) →* TauCeti.WreathProduct D Q where
  toFun w := ⟨w.left, MulAction.toPermHom Q Q w.right⟩
  map_one' := SemidirectProduct.ext rfl (map_one _)
  map_mul' a b := by
    apply SemidirectProduct.ext
    · funext q; simp [TauCeti.PermutationWreathProduct.mul_left, RegularWreathProduct.mul_left]
    · exact map_mul _ a.right b.right

/-- `regularToWreathProductHom` is injective. -/
theorem regularToWreathProductHom_injective (D Q : Type*) [Group D] [Group Q] :
    Function.Injective (regularToWreathProductHom D Q) := by
  intro a b h
  ext q
  · exact congrFun (congrArg SemidirectProduct.left h) q
  · exact MulAction.toPerm_injective (congrArg SemidirectProduct.right h)

/-- Canonical embedding of `CyclicWreathTower p r j` into the permutation wreath product
`TauCeti.WreathProduct C (Fin j → Multiplicative (ZMod p))` induced by a homomorphism
`φ : Multiplicative (ZMod (p ^ r)) →* C`. -/
def cyclicWreathTowerToWreathProduct {p r : ℕ} {C : Type*} [Group C]
    (φ : Multiplicative (ZMod (p ^ r)) →* C) :
    (j : ℕ) → CyclicWreathTower p r j →*
      TauCeti.WreathProduct C (Fin j → Multiplicative (ZMod p))
  | 0 =>
      { toFun := fun (c : Multiplicative (ZMod (p ^ r))) ↦ ⟨fun _ ↦ φ c, 1⟩
        map_one' := SemidirectProduct.ext (funext fun _ ↦ map_one φ) rfl
        map_mul' := fun (c₁ c₂ : Multiplicative (ZMod (p ^ r))) ↦
          SemidirectProduct.ext (funext fun _ ↦ map_mul φ c₁ c₂) rfl }
  | j + 1 =>
      let Q := Multiplicative (ZMod p)
      let ψ : CyclicWreathTower p r j →* TauCeti.WreathProduct C (Fin j → Q) :=
        cyclicWreathTowerToWreathProduct φ j
      let eIdx : (Q × (Fin j → Q)) ≃ (Fin (j + 1) → Q) :=
        (Equiv.prodComm Q (Fin j → Q)).trans (Fin.succFunEquiv Q j).symm
      ((TauCeti.WreathProduct.congr eIdx).toMonoidHom).comp
        (TauCeti.WreathProduct.flatten.comp
          ((TauCeti.WreathProduct.map ψ).comp
            (regularToWreathProductHom (CyclicWreathTower p r j) Q)))

/-- When `φ` is injective, `cyclicWreathTowerToWreathProduct φ j` is injective for every $j$. -/
theorem cyclicWreathTowerToWreathProduct_injective {p r : ℕ} {C : Type*} [Group C]
    {φ : Multiplicative (ZMod (p ^ r)) →* C} (hφ : Function.Injective φ) (j : ℕ) :
    Function.Injective (cyclicWreathTowerToWreathProduct φ j) := by
  induction j with
  | zero =>
      intro (c₁ : Multiplicative (ZMod (p ^ r))) (c₂ : Multiplicative (ZMod (p ^ r))) h
      have h0 : φ c₁ = φ c₂ := congrFun (congrArg SemidirectProduct.left h) default
      exact hφ h0
  | succ j ih =>
      let Q := Multiplicative (ZMod p)
      let eIdx : (Q × (Fin j → Q)) ≃ (Fin (j + 1) → Q) :=
        (Equiv.prodComm Q (Fin j → Q)).trans (Fin.succFunEquiv Q j).symm
      have hmap_inj : Function.Injective
          (TauCeti.WreathProduct.map (ι := Q) (cyclicWreathTowerToWreathProduct φ j)) := by
        intro w₁ w₂ h
        apply SemidirectProduct.ext
        · funext q
          have hq := congrFun (congrArg SemidirectProduct.left h) q
          simp only [TauCeti.WreathProduct.map_left] at hq
          exact ih hq
        · have hr := congrArg SemidirectProduct.right h
          simpa only [TauCeti.WreathProduct.map_right] using hr
      exact (TauCeti.WreathProduct.congr eIdx).injective.comp
        (TauCeti.WreathProduct.flatten_injective.comp
          (hmap_inj.comp (regularToWreathProductHom_injective _ Q)))

private def wreathProductSumHom (C ι₁ ι₂ : Type*) [Group C] :
    TauCeti.WreathProduct C ι₁ × TauCeti.WreathProduct C ι₂ →*
      TauCeti.WreathProduct C (ι₁ ⊕ ι₂) where
  toFun w := ⟨Sum.elim w.1.left w.2.left, Equiv.Perm.sumCongr w.1.right w.2.right⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext x; cases x <;> rfl
    · ext x; cases x <;> rfl
  map_mul' a b := by
    apply SemidirectProduct.ext
    · funext x
      cases x <;> simp [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def]
    · ext x; cases x <;> rfl

private theorem wreathProductSumHom_injective (C ι₁ ι₂ : Type*) [Group C] :
    Function.Injective (wreathProductSumHom C ι₁ ι₂) := by
  intro a b h
  refine Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)
  · funext i₁; exact congrFun (congrArg SemidirectProduct.left h) (Sum.inl i₁)
  · ext i₁
    exact Sum.inl.inj (congrFun (congrArg Equiv.toFun (congrArg SemidirectProduct.right h))
      (Sum.inl i₁))
  · funext i₂; exact congrFun (congrArg SemidirectProduct.left h) (Sum.inr i₂)
  · ext i₂
    exact Sum.inr.inj (congrFun (congrArg Equiv.toFun (congrArg SemidirectProduct.right h))
      (Sum.inr i₂))

private theorem exists_inj_zmod_pow_of_isCyclic (p : ℕ) [Fact p.Prime] (C : Type*) [Group C]
    [Finite C] [IsCyclic C] :
    ∃ φ : Multiplicative (ZMod (p ^ padicValNat p (Nat.card C))) →* C,
      Function.Injective φ := by
  have hp : p.Prime := Fact.out
  set r := padicValNat p (Nat.card C)
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hdvd : p ^ r ∣ Nat.card C := by
    change p ^ padicValNat p (Nat.card C) ∣ Nat.card C
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (Nat.card C)
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hord_g : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers hg
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hm; exact Nat.card_pos.ne' hm
  have hord_gm : orderOf (g ^ m) = p ^ r := by
    rw [orderOf_pow, hord_g, hm, Nat.gcd_eq_right (dvd_mul_left _ _),
      Nat.mul_div_cancel _ hm_pos]
  let φ : Multiplicative (ZMod (p ^ r)) →* C :=
    { toFun := fun x ↦ (g ^ m) ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change (g ^ m) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          (g ^ m) ^ (Multiplicative.toAdd x).val * (g ^ m) ^ (Multiplicative.toAdd y).val
        have hmod_exp : ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % p ^ r =
            ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % orderOf (g ^ m) :=
          congrArg (fun d ↦ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % d)
            hord_gm.symm
        rw [ZMod.val_add, hmod_exp, pow_mod_orderOf, pow_add] }
  refine ⟨φ, fun x y hxy ↦ ?_⟩
  have hmod : (Multiplicative.toAdd x).val ≡ (Multiplicative.toAdd y).val [MOD orderOf (g ^ m)] :=
    pow_eq_pow_iff_modEq.mp hxy
  rw [hord_gm] at hmod
  have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact hmod
  exact Multiplicative.toAdd.injective (ZMod.val_injective (p ^ r) hval)

private theorem padicValNat_factorial_pow_log_add {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    padicValNat p k.factorial =
      padicValNat p (p ^ Nat.log p k).factorial +
        padicValNat p (k - p ^ Nat.log p k).factorial := by
  have hp : p.Prime := Fact.out
  set j := Nat.log p k
  have hle : p ^ j ≤ k := Nat.pow_log_le_self p (by omega)
  have hlt : k < p ^ (j + 1) := Nat.lt_pow_succ_log_self hp.one_lt k
  have hk_eq : k = p ^ j + (k - p ^ j) := (Nat.add_sub_of_le hle).symm
  have hlog_k : Nat.log p k < j + 1 := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).mpr hlt
  have hlog_pj : Nat.log p (p ^ j) < j + 1 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (pow_pos hp.pos j).ne').mpr
      (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have hlog_sub : Nat.log p (k - p ^ j) < j + 1 := by
    rcases eq_or_ne (k - p ^ j) 0 with h0 | hne
    · simp [h0]
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hne).mpr (by omega)
  simp only [Nat.padicValNat_def]
  rw [multiplicity_factorial hlog_k, multiplicity_factorial hlog_pj,
    multiplicity_factorial hlog_sub, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨q, hq⟩ := pow_dvd_pow p (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2)
  rw [hk_eq, hq, Nat.mul_add_div (pow_pos hp.pos s),
    Nat.mul_div_cancel_left q (pow_pos hp.pos s), add_tsub_cancel_left]

/-- For a finite cyclic group $C$, a prime $p$, and $k \in \mathbb{N}$, there exists a finite
family of cyclic wreath towers `CyclicWreathTower p r (j i)` ($r = v_p(|C|)$) whose direct product
embeds injectively into `TauCeti.WreathProduct C (Fin k)` with order
$p^{k \cdot r + v_p(k!)}$. -/
theorem exists_inj_pi_cyclicWreathTower_wreathProduct_fin (p : ℕ) [Fact p.Prime]
    (C : Type*) [Group C] [Finite C] [IsCyclic C] (k : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → ℕ)
      (ψ : ((i : ι) → CyclicWreathTower p (padicValNat p (Nat.card C)) (j i)) →*
        TauCeti.WreathProduct C (Fin k)),
      Function.Injective ψ ∧
        Nat.card ((i : ι) → CyclicWreathTower p (padicValNat p (Nat.card C)) (j i)) =
          p ^ (k * padicValNat p (Nat.card C) + padicValNat p k.factorial) := by
  have hp : p.Prime := Fact.out
  set r := padicValNat p (Nat.card C)
  obtain ⟨φ, hφ⟩ := exists_inj_zmod_pow_of_isCyclic p C
  induction k using Nat.strongRecOn with
  | ind k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · refine ⟨Empty, inferInstance, Empty.elim, 1,
          fun _ _ _ ↦ funext fun x ↦ Empty.elim x, by rw [Nat.padicValNat_def]; simp⟩
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        set j₀ := Nat.log p k
        have hle : p ^ j₀ ≤ k := Nat.pow_log_le_self p hk0
        set k' := k - p ^ j₀
        have hk'_lt : k' < k := by have := pow_pos hp.pos j₀; omega
        obtain ⟨ι', _, j', ψ', hψ'_inj, hψ'_card⟩ := ih k' hk'_lt
        let Q := Multiplicative (ZMod p)
        have hcard_idx : Fintype.card (Fin j₀ → Q) = p ^ j₀ := by
          rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
            Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        let e_idx : (Fin j₀ → Q) ≃ Fin (p ^ j₀) := Fintype.equivFinOfCardEq hcard_idx
        let ψ₀ : CyclicWreathTower p r j₀ →* TauCeti.WreathProduct C (Fin (p ^ j₀)) :=
          (TauCeti.WreathProduct.congr e_idx).toMonoidHom.comp
            (cyclicWreathTowerToWreathProduct φ j₀)
        have hψ₀_inj : Function.Injective ψ₀ :=
          (TauCeti.WreathProduct.congr e_idx).injective.comp
            (cyclicWreathTowerToWreathProduct_injective hφ j₀)
        have hk_split : p ^ j₀ + k' = k := Nat.add_sub_of_le hle
        let e_sum : Fin (p ^ j₀) ⊕ Fin k' ≃ Fin k := finSumFinEquiv.trans (finCongr hk_split)
        let e_prod : ((i : Option ι') → CyclicWreathTower p r (Option.elim i j₀ j')) ≃*
            CyclicWreathTower p r j₀ × ((i : ι') → CyclicWreathTower p r (j' i)) :=
          { toFun := fun f ↦ (f none, fun i ↦ f (some i))
            invFun := fun fg i ↦ Option.casesOn i fg.1 fg.2
            left_inv := fun f ↦ funext fun i ↦ by cases i <;> rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        let ψ : ((i : Option ι') → CyclicWreathTower p r (Option.elim i j₀ j')) →*
            TauCeti.WreathProduct C (Fin k) :=
          ((TauCeti.WreathProduct.congr e_sum).toMonoidHom).comp
            ((wreathProductSumHom C (Fin (p ^ j₀)) (Fin k')).comp
              ((ψ₀.prodMap ψ').comp e_prod.toMonoidHom))
        have hψ_inj : Function.Injective ψ :=
          (TauCeti.WreathProduct.congr e_sum).injective.comp
            ((wreathProductSumHom_injective C (Fin (p ^ j₀)) (Fin k')).comp
              ((Function.Injective.prodMap hψ₀_inj hψ'_inj).comp e_prod.injective))
        refine ⟨Option ι', inferInstance, fun i ↦ Option.elim i j₀ j', ψ, hψ_inj, ?_⟩
        rw [Nat.card_congr e_prod.toEquiv, Nat.card_prod, natCard_cyclicWreathTower p r j₀,
          hψ'_card, ← pow_add]
        congr 1
        have hfact : padicValNat p k.factorial =
            padicValNat p (p ^ j₀).factorial + padicValNat p k'.factorial :=
          padicValNat_factorial_pow_log_add (p := p) hk1
        have hmul_r : r * p ^ j₀ + k' * r = k * r := by rw [mul_comm r, ← add_mul, hk_split]
        omega

/-- For an odd prime $p$, a finite cyclic group $C$, and $k \in \mathbb{N}$, the Thompson subgroup
of every Sylow $p$-subgroup of `TauCeti.WreathProduct C (Fin k)` ($C \wr S_k$) is elementary
abelian. -/
theorem thompsonSubgroup_isElemAbelian_sylow_wreathProduct_fin (p : ℕ) [Fact p.Prime]
    (hp_odd : Odd p) (C : Type*) [Group C] [Finite C] [IsCyclic C] (k : ℕ)
    (P : Sylow p (TauCeti.WreathProduct C (Fin k))) :
    (Subgroup.thompsonSubgroup p P).IsElemAbelian p := by
  have hp : p.Prime := Fact.out
  have : Finite (TauCeti.WreathProduct C (Fin k)) :=
    Finite.of_equiv ((Fin k → C) × Equiv.Perm (Fin k)) (SemidirectProduct.equivProd).symm
  obtain ⟨ι, _, j, ψ, hψ_inj, hψ_card⟩ :=
    exists_inj_pi_cyclicWreathTower_wreathProduct_fin p C k
  refine isElemAbelian_thompsonSubgroup_sylow_of_inj_pi_tower hp_odd ψ hψ_inj ?_ P
  rw [hψ_card]
  congr 1
  rw [TauCeti.WreathProduct.card, Nat.card_fin]
  have hC_pos : 0 < Nat.card C := Nat.card_pos
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (pow_ne_zero k hC_pos.ne') (Nat.factorial_ne_zero k),
    Nat.multiplicity_pow (Nat.card C) k]

end PermutationWreathEmbedding

/-! ### 3. Orthonormal Bases of Finite Hermitian Spaces and Block Unitary Embeddings -/

section HermitianAndBlockEmbedding

private theorem exists_mul_frobeniusConj_eq_of_fixed (p₀ f : ℕ) [Fact p₀.Prime] (hf : f ≠ 0)
    {a : GaloisField p₀ (f * 2)} (ha0 : a ≠ 0) (ha : frobeniusConj p₀ f a = a) :
    ∃ c : GaloisField p₀ (f * 2), c ≠ 0 ∧ c * frobeniusConj p₀ f c = a := by
  classical
  let K := GaloisField p₀ (f * 2)
  let _ := Fintype.ofFinite K
  set q := p₀ ^ f
  have hq : 1 < q := Nat.one_lt_pow hf (Fact.out : p₀.Prime).one_lt
  have hcardK : Fintype.card K = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (GaloisField.card p₀ (f * 2) (mul_ne_zero hf two_ne_zero)).trans (pow_mul p₀ f 2)
  have hcardU : Fintype.card Kˣ = (q + 1) * (q - 1) := by
    rw [Fintype.card_units, hcardK]
    zify [hq.le, show 1 ≤ q ^ 2 by nlinarith]
    ring
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = (q + 1) * (q - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcardU]
  have hord_gp : orderOf (g ^ (q + 1)) = q - 1 := by
    rw [orderOf_pow, hord_g, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by omega)]
  let u₀ : Kˣ := Units.mk0 a ha0
  have hu₀_pow : u₀ ^ (q - 1) = 1 := by
    apply Units.ext
    push_cast
    have h1 : a ^ (q - 1) * a = a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), ← frobeniusConj_apply]
      exact ha
    exact mul_right_cancel₀ ha0 (h1.trans (one_mul a).symm)
  have hsub : (Subgroup.zpowers (g ^ (q + 1)) : Set Kˣ).toFinset =
      Finset.univ.filter fun z : Kˣ ↦ z ^ (q - 1) = 1 := by
    refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
    · rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hz
      rcases hz with ⟨t, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      calc ((g ^ (q + 1)) ^ t) ^ (q - 1)
          = (g ^ (q + 1)) ^ (t * ((q - 1 : ℕ) : ℤ)) :=
            (zpow_natCast _ _).symm.trans (zpow_mul _ _ _).symm
        _ = (g ^ (q + 1)) ^ (((q - 1 : ℕ) : ℤ) * t) :=
            congrArg ((g ^ (q + 1)) ^ ·) (mul_comm _ _)
        _ = ((g ^ (q + 1)) ^ (q - 1)) ^ t := by rw [zpow_mul, zpow_natCast]
        _ = 1 := by rw [← hord_gp, pow_orderOf_eq_one, one_zpow]
    · have hcard_zp : (Subgroup.zpowers (g ^ (q + 1)) : Set Kˣ).toFinset.card = q - 1 := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        exact (Nat.card_zpowers _).trans hord_gp
      rw [hcard_zp]
      have hinj : Function.Injective (fun z : Finset.univ.filter (fun z : Kˣ ↦ z ^ (q - 1) = 1) ↦
          (z.1 : K)) := fun _ _ h ↦ Subtype.ext (Units.ext h)
      have hroots : ((Finset.univ.filter (fun z : Kˣ ↦ z ^ (q - 1) = 1)).attach.image
          fun z ↦ (z.1 : K)) ⊆ (Polynomial.X ^ (q - 1) - Polynomial.C (1 : K)).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, -, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : K))]
        simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact congrArg Units.val (Finset.mem_filter.mp z.2).2
      calc (Finset.univ.filter fun z : Kˣ ↦ z ^ (q - 1) = 1).card
          = ((Finset.univ.filter fun z : Kˣ ↦ z ^ (q - 1) = 1).attach.image
              fun z ↦ (z.1 : K)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
        _ ≤ (Polynomial.X ^ (q - 1) - Polynomial.C (1 : K)).roots.toFinset.card :=
            Finset.card_le_card hroots
        _ ≤ (Polynomial.X ^ (q - 1) - Polynomial.C (1 : K)).natDegree :=
            (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
        _ = q - 1 := Polynomial.natDegree_X_pow_sub_C (1 : K)
  have hu₀_mem : u₀ ∈ (Subgroup.zpowers (g ^ (q + 1)) : Set Kˣ).toFinset := by
    rw [hsub, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hu₀_pow⟩
  rw [Set.mem_toFinset, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hu₀_mem
  rcases hu₀_mem with ⟨t, ht⟩
  refine ⟨((g ^ t : Kˣ) : K), (g ^ t).ne_zero, ?_⟩
  rw [frobeniusConj_apply, ← pow_succ']
  have hval : (((g ^ (q + 1)) ^ t : Kˣ) : K) = a := congrArg Units.val ht
  have hgrp : (g ^ t) ^ (q + 1) = (g ^ (q + 1)) ^ t := by
    calc (g ^ t) ^ (q + 1)
        = g ^ (t * ((q + 1 : ℕ) : ℤ)) := (zpow_natCast _ _).symm.trans (zpow_mul _ _ _).symm
      _ = g ^ (((q + 1 : ℕ) : ℤ) * t) := by congr 1; ring
      _ = (g ^ (q + 1)) ^ t := (zpow_mul _ _ _).trans (by rw [zpow_natCast])
  calc (((g ^ t : Kˣ) : K)) ^ (p₀ ^ f + 1)
      = (((g ^ t) ^ (q + 1) : Kˣ) : K) := by push_cast; rfl
    _ = (((g ^ (q + 1)) ^ t : Kˣ) : K) := congrArg Units.val hgrp
    _ = a := hval

private theorem exists_orthonormal_basis_hermitian {p₀ f m : ℕ} [Fact p₀.Prime] (hf : f ≠ 0)
    {V : Type*} [AddCommGroup V] [Module (GaloisField p₀ (f * 2)) V]
    [FiniteDimensional (GaloisField p₀ (f * 2)) V]
    (hdim : Module.finrank (GaloisField p₀ (f * 2)) V = m)
    (B : V → V → GaloisField p₀ (f * 2))
    (hB_add : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hB_smul : ∀ (c : GaloisField p₀ (f * 2)) (x y : V), B x (c • y) = c * B x y)
    (hB_symm : ∀ x y, frobeniusConj p₀ f (B x y) = B y x)
    (hB_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ b : Basis (Fin m) (GaloisField p₀ (f * 2)) V,
      ∀ i j : Fin m, B (b i) (b j) = if i = j then 1 else 0 := by
  let K := GaloisField p₀ (f * 2)
  let σ := frobeniusConj p₀ f
  have hB_zero_right : ∀ x : V, B x 0 = 0 := fun x ↦ by
    have h := hB_smul 0 x 0; simpa using h
  have hB_sub : ∀ x y₁ y₂ : V, B x (y₁ - y₂) = B x y₁ - B x y₂ := fun x y₁ y₂ ↦ by
    rw [sub_eq_add_neg, hB_add, ← neg_one_smul K y₂, hB_smul, neg_one_mul, ← sub_eq_add_neg]
  have hB_sum : ∀ {n' : ℕ} (s : Finset (Fin n')) (x : V) (g : Fin n' → V),
      B x (∑ a ∈ s, g a) = ∑ a ∈ s, B x (g a) := by
    intro n' s x g
    induction s using Finset.induction_on with
    | empty => simp [hB_zero_right]
    | insert a s ha ih => simp [Finset.sum_insert ha, hB_add, ih]
  have hB_add_left : ∀ x₁ x₂ y : V, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦
    σ.injective (by simp only [σ, hB_symm, hB_add, map_add])
  have hB_smul_left : ∀ (c : K) (x y : V), B (c • x) y = σ c * B x y := fun c x y ↦
    σ.injective (by simp only [σ, hB_symm, hB_smul, map_mul, frobeniusConj_frobeniusConj])
  have hstep : ∀ k : ℕ, k < m → ∀ u : Fin k → V,
      (∀ a b : Fin k, B (u a) (u b) = if a = b then 1 else 0) →
      ∃ w : V, B w w = 1 ∧ ∀ a : Fin k, B (u a) w = 0 := by
    intro k hk u hu
    let L : V →ₗ[K] (Fin k → K) :=
      { toFun := fun w a ↦ B (u a) w
        map_add' := fun w₁ w₂ ↦ funext fun a ↦ hB_add (u a) w₁ w₂
        map_smul' := fun c w ↦ funext fun a ↦ hB_smul c (u a) w }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hle : m ≤ k := calc
        m = Module.finrank K V := hdim.symm
        _ ≤ Module.finrank K (Fin k → K) :=
          LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
        _ = k := (Module.finrank_pi (R := K)).trans (by simp)
      omega
    obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hw₀_orth : ∀ a : Fin k, B (u a) w₀ = 0 := fun a ↦ congr_fun hw₀_ker a
    have hex_e : ∃ e : V, B w₀ e ≠ 0 := by
      by_contra hall; push Not at hall; exact hw₀_ne (hB_nondeg w₀ hall)
    obtain ⟨e, he⟩ := hex_e
    let z : V := e - ∑ a : Fin k, B (u a) e • u a
    have hz_orth : ∀ a : Fin k, B (u a) z = 0 := by
      intro a
      rw [hB_sub, hB_sum, Finset.sum_eq_single a]
      · simp [hB_smul, hu a a]
      · intro b _ hba
        rw [hB_smul, hu a b, ite_eq_right_iff.mpr (fun h ↦ absurd h hba.symm), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hw₀z : B w₀ z ≠ 0 := by
      rw [hB_sub, hB_sum]
      have horth' : ∀ a : Fin k, B w₀ (B (u a) e • u a) = 0 := fun a ↦ by
        rw [hB_smul, ← hB_symm (u a) w₀, hw₀_orth a, map_zero, mul_zero]
      simp [horth', he]
    have hex_noniso : ∃ y : V, B y y ≠ 0 ∧ ∀ a : Fin k, B (u a) y = 0 := by
      by_cases hw₀_iso : B w₀ w₀ ≠ 0
      · exact ⟨w₀, hw₀_iso, hw₀_orth⟩
      · push Not at hw₀_iso
        by_cases hz_iso : B z z ≠ 0
        · exact ⟨z, hz_iso, hz_orth⟩
        · push Not at hz_iso
          let z' : V := (B w₀ z)⁻¹ • z
          have hz'_orth : ∀ a : Fin k, B (u a) z' = 0 := fun a ↦ by
            rw [hB_smul, hz_orth a, mul_zero]
          have hw₀z' : B w₀ z' = 1 := by rw [hB_smul, inv_mul_cancel₀ hw₀z]
          have hz'w₀ : B z' w₀ = 1 := by rw [← hB_symm, hw₀z', map_one]
          have hz'_iso : B z' z' = 0 := by
            rw [hB_smul, hB_smul_left, hz_iso, mul_zero, mul_zero]
          have hcomb : ∀ α : K, B (α • w₀ + z') (α • w₀ + z') = σ α + α := fun α ↦ by
            simp only [hB_add_left, hB_add, hB_smul_left, hB_smul, hw₀_iso, hw₀z', hz'w₀,
              hz'_iso]
            ring
          have horth_comb : ∀ (α : K) (a : Fin k), B (u a) (α • w₀ + z') = 0 := fun α a ↦ by
            rw [hB_add, hB_smul, hw₀_orth a, hz'_orth a, mul_zero, add_zero]
          by_cases hp2 : (2 : K) = 0
          · classical
            open scoped Polynomial in
            let _ := Fintype.ofFinite K
            set q := p₀ ^ f
            have hq : 1 < q := Nat.one_lt_pow hf (Fact.out : p₀.Prime).one_lt
            have hcardK : Fintype.card K = q ^ 2 := by
              rw [← Nat.card_eq_fintype_card]
              exact (GaloisField.card p₀ (f * 2) (mul_ne_zero hf two_ne_zero)).trans
                (pow_mul p₀ f 2)
            let trMap : K → K := fun x ↦ x ^ q + x
            have htr_add : ∀ x y : K, trMap (x + y) = trMap x + trMap y := fun x y ↦ by
              dsimp only [trMap, q]; rw [add_pow_char_pow]; ring
            have htr_sub : ∀ x y : K, trMap (x - y) = trMap x - trMap y := fun x y ↦ by
              have h := htr_add (x - y) y; rw [sub_add_cancel] at h; exact eq_sub_of_add_eq h.symm
            have hfiber : ∀ y ∈ Finset.univ.image trMap,
                (Finset.univ.filter fun x : K ↦ trMap x = y).card ≤ q := by
              intro y hy
              obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hy
              have hinj : Set.InjOn (fun x : K ↦ x - x₀)
                  (Finset.univ.filter fun x : K ↦ trMap x = trMap x₀) :=
                fun _ _ _ _ h ↦ sub_left_inj.mp h
              have hsub_roots : ((Finset.univ.filter fun x : K ↦ trMap x = trMap x₀).image
                  fun x ↦ x - x₀) ⊆ (Polynomial.X ^ q + Polynomial.X).roots.toFinset := by
                intro w hw
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
                have hx0 : trMap (x - x₀) = 0 := by
                  rw [htr_sub, (Finset.mem_filter.mp hx).2, sub_self]
                have hne_poly : (Polynomial.X ^ q + Polynomial.X : K[X]) ≠ 0 := by
                  intro h0
                  have hdeg := congrArg Polynomial.natDegree h0
                  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] at hdeg
                  · simp at hdeg; omega
                  · simp [hq]
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hne_poly]
                simpa [Polynomial.IsRoot.def, trMap] using hx0
              calc (Finset.univ.filter fun x : K ↦ trMap x = trMap x₀).card
                  = ((Finset.univ.filter fun x : K ↦ trMap x = trMap x₀).image
                      fun x ↦ x - x₀).card := (Finset.card_image_of_injOn hinj).symm
                _ ≤ (Polynomial.X ^ q + Polynomial.X).roots.toFinset.card :=
                    Finset.card_le_card hsub_roots
                _ ≤ (Polynomial.X ^ q + Polynomial.X).natDegree :=
                    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
                _ = q := by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp [hq]
            have hcard_sum : q ^ 2 ≤ (Finset.univ.image trMap).card * q := by
              calc q ^ 2 = (Finset.univ : Finset K).card := hcardK.symm
                _ = ∑ y ∈ Finset.univ.image trMap,
                      (Finset.univ.filter fun x : K ↦ trMap x = y).card :=
                    Finset.card_eq_sum_card_fiberwise fun x _ ↦
                      Finset.mem_image_of_mem _ (Finset.mem_univ x)
                _ ≤ ∑ _ ∈ Finset.univ.image trMap, q := Finset.sum_le_sum hfiber
                _ = (Finset.univ.image trMap).card * q := by simp
            have himg_ge : q ≤ (Finset.univ.image trMap).card :=
              Nat.le_of_mul_le_mul_right (by simpa [sq] using hcard_sum) (by omega)
            have himg_sub : Finset.univ.image trMap ⊆
                Finset.univ.filter fun y : K ↦ y ^ q = y := by
              intro y hy
              obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              have hx_card : x ^ (q ^ 2) = x := by rw [← hcardK]; exact FiniteField.pow_card x
              dsimp only [trMap, q]; rw [add_pow_char_pow, ← pow_mul, ← sq, hx_card, add_comm]
            have himg_eq : Finset.univ.image trMap =
                Finset.univ.filter fun y : K ↦ y ^ q = y := by
              refine Finset.eq_of_subset_of_card_le himg_sub ?_
              have hroots_q : (Finset.univ.filter fun y : K ↦ y ^ q = y) ⊆
                  (Polynomial.X ^ q - Polynomial.X : K[X]).roots.toFinset := by
                intro y hy
                rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_X_ne_zero hq)]
                simp [Polynomial.IsRoot.def, (Finset.mem_filter.mp hy).2]
              calc (Finset.univ.filter fun y : K ↦ y ^ q = y).card
                  ≤ (Polynomial.X ^ q - Polynomial.X : K[X]).roots.toFinset.card :=
                    Finset.card_le_card hroots_q
                _ ≤ (Polynomial.X ^ q - Polynomial.X : K[X]).natDegree :=
                    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
                _ = q := Polynomial.natDegree_X_pow_sub_X hq
                _ ≤ (Finset.univ.image trMap).card := himg_ge
            have h1_mem : (1 : K) ∈ Finset.univ.image trMap := by
              rw [himg_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, one_pow q⟩
            obtain ⟨α, -, hα⟩ := Finset.mem_image.mp h1_mem
            have hα' : σ α + α = 1 := by
              change frobeniusConj p₀ f α + α = 1; rw [frobeniusConj_apply]; exact hα
            exact ⟨α • w₀ + z', by rw [hcomb α, hα']; exact one_ne_zero, horth_comb α⟩
          · exact ⟨(1 : K) • w₀ + z',
              by rw [hcomb 1, map_one, one_add_one_eq_two]; exact hp2, horth_comb 1⟩
    obtain ⟨y, hy_ne, hy_orth⟩ := hex_noniso
    obtain ⟨c, _, hc⟩ := exists_mul_frobeniusConj_eq_of_fixed p₀ f hf hy_ne (hB_symm y y)
    refine ⟨c⁻¹ • y, ?_, fun a ↦ by rw [hB_smul, hy_orth a, mul_zero]⟩
    rw [hB_smul, hB_smul_left, map_inv₀]
    calc c⁻¹ * ((σ c)⁻¹ * B y y) = (c * σ c)⁻¹ * B y y := by rw [mul_inv]; ring
      _ = 1 := by rw [hc, inv_mul_cancel₀ hy_ne]
  have hbuild : ∀ k : ℕ, k ≤ m →
      ∃ u : Fin k → V, ∀ a b : Fin k, B (u a) (u b) = if a = b then 1 else 0 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
    | succ k ih =>
        intro hk
        obtain ⟨u, hu⟩ := ih (Nat.le_of_succ_le hk); obtain ⟨w, hw1, hworth⟩ := hstep k hk u hu
        refine ⟨Fin.snoc u w, fun a b ↦ ?_⟩
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [hw1]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last b').symm, ↓reduceIte]
          rw [← hB_symm, hworth b', map_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last a', ↓reduceIte]
          exact hworth a'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]; exact hu a' b'
  obtain ⟨u, hu⟩ := hbuild m (le_refl m)
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro g hg b
    have h0 : B (u b) (∑ a : Fin m, g a • u a) = 0 := by rw [hg, hB_zero_right]
    rw [hB_sum, Finset.sum_eq_single b] at h0
    · rw [hB_smul, hu b b, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one] at h0; exact h0
    · intro a _ hab
      rw [hB_smul, hu b a, ite_eq_right_iff.mpr (fun h ↦ absurd h hab.symm), mul_zero]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' u hli (by simp [hdim]), fun i j ↦ by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank']; exact hu i j⟩

private noncomputable def unitaryGroupHomOfHermitianAction
    {p₀ f m : ℕ} [Fact p₀.Prime] {V : Type*} [AddCommGroup V] [Module (GaloisField p₀ (f * 2)) V]
    (B : V → V → GaloisField p₀ (f * 2)) (hB_add : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hB_smul : ∀ (c : GaloisField p₀ (f * 2)) (x y : V), B x (c • y) = c * B x y)
    (hB_symm : ∀ x y, frobeniusConj p₀ f (B x y) = B y x)
    (b : Basis (Fin m) (GaloisField p₀ (f * 2)) V)
    (hb : ∀ i j : Fin m, B (b i) (b j) = if i = j then 1 else 0)
    {G : Type*} [Group G] (ρ : G →* (V →ₗ[GaloisField p₀ (f * 2)] V))
    (hρ_isom : ∀ (g : G) (x y : V), B (ρ g x) (ρ g y) = B x y) :
    G →* Matrix.unitaryGroup (Fin m) (GaloisField p₀ (f * 2)) := by
  let K := GaloisField p₀ (f * 2); let σ := frobeniusConj p₀ f
  have hB_zero_right : ∀ x : V, B x 0 = 0 := fun x ↦ by have h := hB_smul 0 x 0; simpa using h
  have hB_sum_right : ∀ (x : V) (g : Fin m → V), B x (∑ j, g j) = ∑ j, B x (g j) := by
    intro x g; induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [hB_zero_right]
    | insert a s ha ih => simp [Finset.sum_insert ha, hB_add, ih]
  have hB_add_left : ∀ x₁ x₂ y : V, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦
    σ.injective (by simp only [σ, hB_symm, hB_add, map_add])
  have hB_smul_left : ∀ (c : K) (x y : V), B (c • x) y = σ c * B x y := fun c x y ↦
    σ.injective (by simp only [σ, hB_symm, hB_smul, map_mul, frobeniusConj_frobeniusConj])
  have hB_zero_left : ∀ y : V, B 0 y = 0 := fun y ↦
    σ.injective (by simp only [σ, hB_symm, hB_zero_right, map_zero])
  have hB_sum_left : ∀ (g : Fin m → V) (y : V), B (∑ i, g i) y = ∑ i, B (g i) y := by
    intro g y; induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [hB_zero_left]
    | insert a s ha ih => simp [Finset.sum_insert ha, hB_add_left, ih]
  refine
    { toFun := fun g ↦ ⟨LinearMap.toMatrix b b (ρ g), ?_⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ Subtype.ext (by simp [LinearMap.toMatrix_mul]) }
  rw [mem_unitaryGroup_galoisField_iff]; ext a c
  let M := LinearMap.toMatrix b b (ρ g)
  have hcol : ∀ j : Fin m, ρ g (b j) = ∑ i : Fin m, M i j • b i := fun j ↦ by
    refine b.repr.injective (Finsupp.ext fun i ↦ ?_)
    have h := congr_fun (LinearMap.toMatrix_mulVec_repr b b (ρ g) (b j)) i
    simp only [Matrix.mulVec, dotProduct, Basis.repr_self, Finsupp.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    have hsum_apply : ∀ (s : Finset (Fin m)) (f : Fin m → (Fin m →₀ K)),
        (∑ x ∈ s, f x) i = ∑ x ∈ s, f x i := fun s f ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [map_sum, hsum_apply]
    simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact h.symm
  have hisom := hρ_isom g (b a) (b c)
  rw [hcol a, hcol c, hB_sum_left] at hisom
  simp_rw [hB_sum_right, hB_smul_left, hB_smul, hb] at hisom
  have hsimp : ∑ i : Fin m, ∑ j : Fin m, σ (M i a) * (M j c * if i = j then (1 : K) else 0) =
      ∑ i : Fin m, σ (M i a) * M i c := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsimp] at hisom; change ∑ i : Fin m, σ (M i a) * M i c = if a = c then 1 else 0; exact hisom

private theorem unitaryGroupHomOfHermitianAction_injective
    {p₀ f m : ℕ} [Fact p₀.Prime] {V : Type*} [AddCommGroup V] [Module (GaloisField p₀ (f * 2)) V]
    (B : V → V → GaloisField p₀ (f * 2)) (hB_add : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hB_smul : ∀ (c : GaloisField p₀ (f * 2)) (x y : V), B x (c • y) = c * B x y)
    (hB_symm : ∀ x y, frobeniusConj p₀ f (B x y) = B y x)
    (b : Basis (Fin m) (GaloisField p₀ (f * 2)) V)
    (hb : ∀ i j : Fin m, B (b i) (b j) = if i = j then 1 else 0)
    {G : Type*} [Group G] (ρ : G →* (V →ₗ[GaloisField p₀ (f * 2)] V))
    (hρ_isom : ∀ (g : G) (x y : V), B (ρ g x) (ρ g y) = B x y) (hρ_inj : Function.Injective ρ) :
    Function.Injective
      (unitaryGroupHomOfHermitianAction B hB_add hB_smul hB_symm b hb ρ hρ_isom) := by
  intro g₁ g₂ h
  have hval : (LinearMap.toMatrix b b) (ρ g₁) = (LinearMap.toMatrix b b) (ρ g₂) := by
    simpa [unitaryGroupHomOfHermitianAction] using congrArg Subtype.val h
  exact hρ_inj ((LinearMap.toMatrix b b).injective hval)

private noncomputable def wreathProductToUnitaryGroupHom
    {p₀ f m k n : ℕ} [Fact p₀.Prime]
    {C : Type*} [Group C]
    (φ : C →* Matrix.unitaryGroup (Fin m) (GaloisField p₀ (f * 2)))
    (hkm : k * m ≤ n) :
    TauCeti.WreathProduct C (Fin k) →*
      Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)) := by
  let K := GaloisField p₀ (f * 2)
  let σ := frobeniusConj p₀ f
  have hcard : Fintype.card ((Fin k × Fin m) ⊕ Fin (n - k * m)) = n := by
    simp [Nat.add_sub_of_le hkm]
  let idxEquiv : (Fin k × Fin m) ⊕ Fin (n - k * m) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let blockMat : TauCeti.WreathProduct C (Fin k) →
      Matrix (Fin k × Fin m) (Fin k × Fin m) K := fun w ↦
    Matrix.of fun p₁ p₂ ↦ if p₁.1 = w.right p₂.1 then (φ (w.left p₁.1)).1 p₁.2 p₂.2 else 0
  have hblock_one : blockMat 1 = 1 := by
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [blockMat, Matrix.of_apply, SemidirectProduct.one_right, Equiv.Perm.one_apply,
      SemidirectProduct.one_left, Pi.one_apply, map_one, Submonoid.coe_one, Matrix.one_apply,
      Prod.mk.injEq]
    split_ifs <;> simp_all
  have hblock_mul : ∀ w₁ w₂ : TauCeti.WreathProduct C (Fin k),
      blockMat (w₁ * w₂) = blockMat w₁ * blockMat w₂ := by
    intro w₁ w₂
    ext ⟨r₁, s₁⟩ ⟨r₃, s₃⟩
    simp only [blockMat, Matrix.of_apply, SemidirectProduct.mul_right, Equiv.Perm.coe_mul,
      Function.comp_apply, TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def,
      map_mul, Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (w₂.right r₃)]
    · by_cases hr : r₁ = w₁.right (w₂.right r₃)
      · subst hr; simp [w₁.right.symm_apply_apply _]
      · simp [hr]
    · intro r₂ _ hr₂; simp [hr₂]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hblock_unitary : ∀ w : TauCeti.WreathProduct C (Fin k),
      ((blockMat w).map σ)ᵀ * blockMat w = 1 := by
    intro w
    ext ⟨r₁, s₁⟩ ⟨r₂, s₂⟩
    simp only [blockMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single (w.right r₁)]
    · by_cases hr : r₁ = r₂
      · subst hr
        have hunit := (mem_unitaryGroup_galoisField_iff p₀ f (φ (w.left (w.right r₁))).1).mp
          (φ (w.left (w.right r₁))).2
        simp only [σ, frobeniusConj_apply]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hunit s₁) s₂
      · have hne : w.right r₁ ≠ w.right r₂ := fun h ↦ hr (w.right.injective h)
        simp [hr, hne]
    · intro r _ hr; simp [hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hreidx_mul : ∀ A B : Matrix ((Fin k × Fin m) ⊕ Fin (n - k * m))
      ((Fin k × Fin m) ⊕ Fin (n - k * m)) K,
      Matrix.reindex idxEquiv idxEquiv (A * B) =
        Matrix.reindex idxEquiv idxEquiv A * Matrix.reindex idxEquiv idxEquiv B := fun A B ↦ by
    simp only [Matrix.reindex_apply]
    exact Matrix.submatrix_mul A B idxEquiv.symm idxEquiv.symm idxEquiv.symm
      idxEquiv.symm.bijective
  let fullMat : TauCeti.WreathProduct C (Fin k) → Matrix (Fin n) (Fin n) K := fun w ↦
    Matrix.reindex idxEquiv idxEquiv (Matrix.fromBlocks (blockMat w) 0 0 1)
  refine
    { toFun := fun w ↦ ⟨fullMat w, ?_⟩
      map_one' := Subtype.ext (by simp [fullMat, hblock_one, Matrix.fromBlocks_one])
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (by
        change fullMat (w₁ * w₂) = fullMat w₁ * fullMat w₂
        calc fullMat (w₁ * w₂)
            = Matrix.reindex idxEquiv idxEquiv
                (Matrix.fromBlocks (blockMat w₁ * blockMat w₂) 0 0 1) := by
                simp [fullMat, hblock_mul]
          _ = Matrix.reindex idxEquiv idxEquiv
                (Matrix.fromBlocks (blockMat w₁) 0 0 1 *
                  Matrix.fromBlocks (blockMat w₂) 0 0 1) := by
                rw [Matrix.fromBlocks_multiply]; simp
          _ = fullMat w₁ * fullMat w₂ := hreidx_mul _ _) }
  rw [mem_unitaryGroup_galoisField_iff]
  have hmap_reidx : (fullMat w).map σ =
      Matrix.reindex idxEquiv idxEquiv ((Matrix.fromBlocks (blockMat w) 0 0 1).map σ) := by
    ext i j; simp [fullMat]
  let I_rem : Matrix (Fin (n - k * m)) (Fin (n - k * m)) K := 1
  have hblk_prod : ((Matrix.fromBlocks (blockMat w) 0 0 I_rem).map σ)ᵀ *
      Matrix.fromBlocks (blockMat w) 0 0 I_rem = 1 := by
    have hmap_blk : (Matrix.fromBlocks (blockMat w) 0 0 I_rem).map σ =
        Matrix.fromBlocks ((blockMat w).map σ) 0 0 I_rem := by
      ext x y; cases x <;> cases y <;> simp [I_rem, Matrix.one_apply]
    rw [hmap_blk, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [I_rem, hblock_unitary w, Matrix.fromBlocks_one]
  calc ((fullMat w).map σ)ᵀ * fullMat w
      = Matrix.reindex idxEquiv idxEquiv ((Matrix.fromBlocks (blockMat w) 0 0 1).map σ)ᵀ *
          Matrix.reindex idxEquiv idxEquiv (Matrix.fromBlocks (blockMat w) 0 0 1) := by
          rw [hmap_reidx, Matrix.transpose_reindex]
    _ = Matrix.reindex idxEquiv idxEquiv (((Matrix.fromBlocks (blockMat w) 0 0 1).map σ)ᵀ *
          Matrix.fromBlocks (blockMat w) 0 0 1) := (hreidx_mul _ _).symm
    _ = 1 := by rw [hblk_prod]; ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]

private theorem wreathProductToUnitaryGroupHom_injective
    {p₀ f m k n : ℕ} [Fact p₀.Prime] (hm : 1 ≤ m)
    {C : Type*} [Group C]
    {φ : C →* Matrix.unitaryGroup (Fin m) (GaloisField p₀ (f * 2))}
    (hφ : Function.Injective φ) (hkm : k * m ≤ n) :
    Function.Injective (wreathProductToUnitaryGroupHom φ hkm) := by
  intro w₁ w₂ h
  have hmat := congrArg Subtype.val h
  let hcard : Fintype.card ((Fin k × Fin m) ⊕ Fin (n - k * m)) = n := by
    simp [Nat.add_sub_of_le hkm]
  let idxEquiv : (Fin k × Fin m) ⊕ Fin (n - k * m) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hblk : ∀ (r₁ r₂ : Fin k) (s₁ s₂ : Fin m),
      (if r₁ = w₁.right r₂ then (φ (w₁.left r₁)).1 s₁ s₂ else (0 : GaloisField p₀ (f * 2))) =
        (if r₁ = w₂.right r₂ then (φ (w₂.left r₁)).1 s₁ s₂ else 0) := by
    intro r₁ r₂ s₁ s₂
    simpa [wreathProductToUnitaryGroupHom, idxEquiv] using
      congr_fun (congr_fun hmat (idxEquiv (Sum.inl (r₁, s₁)))) (idxEquiv (Sum.inl (r₂, s₂)))
  let s₀ : Fin m := ⟨0, hm⟩
  have hright : w₁.right = w₂.right := by
    ext r₂
    let U := φ (w₁.left (w₁.right r₂))
    have hU_unit : IsUnit U.1.det := by
      have hU := (mem_unitaryGroup_galoisField_iff p₀ f U.1).mp U.2
      refine isUnit_iff_exists_inv.mpr ⟨Matrix.det ((U.1.map (frobeniusConj p₀ f))ᵀ), ?_⟩
      have hd : Matrix.det ((U.1.map (frobeniusConj p₀ f))ᵀ) * U.1.det = 1 := by
        rw [← Matrix.det_mul, hU, Matrix.det_one]
      exact mul_comm U.1.det _ ▸ hd
    have hcol_ne : ∃ s₁ : Fin m, U.1 s₁ s₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hU_unit.ne_zero (Matrix.det_eq_zero_of_column_eq_zero s₀ hall)
    obtain ⟨s₁, hs₁⟩ := hcol_ne
    have h1 := hblk (w₁.right r₂) r₂ s₁ s₀
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h1
    by_contra hne_val
    have hne : w₁.right r₂ ≠ w₂.right r₂ := fun h ↦ hne_val (congrArg Fin.val h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at h1
    exact hs₁ h1
  apply SemidirectProduct.ext
  · funext r₁
    apply hφ (Subtype.ext (Matrix.ext fun s₁ s₂ ↦ ?_))
    have h1 := hblk r₁ (w₁.right⁻¹ r₁) s₁ s₂
    have hr1 : r₁ = w₁.right (w₁.right⁻¹ r₁) := (w₁.right.apply_symm_apply r₁).symm
    have hr2 : r₁ = w₂.right (w₁.right⁻¹ r₁) := by rw [← hright]; exact hr1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hr2 h)] at h1
    exact h1
  · exact hright

end HermitianAndBlockEmbedding

/-! ### 4. Weir's Coprime-Characteristic Embedding and Oliver's Conjecture (Theorem 1.2) -/

section CoprimeUnitary

private noncomputable def galoisFieldHomOfDvd {p₀ a b : ℕ} [Fact p₀.Prime] (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ∣ b) :
    GaloisField p₀ a →+* GaloisField p₀ b := by
  have hdvd : Module.finrank (ZMod p₀) (GaloisField p₀ a) ∣
      Module.finrank (ZMod p₀) (GaloisField p₀ b) := by
    rw [GaloisField.finrank p₀ ha, GaloisField.finrank p₀ hb]; exact hab
  exact (Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd hdvd)).toRingHom

private theorem exists_inj_unitaryGroup_caseA (p₀ f e : ℕ) [Fact p₀.Prime] (hf : f ≠ 0)
    (he_pos : 1 ≤ e) (he_odd : Odd e) :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (_ : IsCyclic C)
      (φ : C →* Matrix.unitaryGroup (Fin e) (GaloisField p₀ (f * 2))),
      Function.Injective φ ∧ Nat.card C = (p₀ ^ f) ^ e + 1 := by
  classical
  let K := GaloisField p₀ (f * 2); let E := GaloisField p₀ (f * (2 * e))
  let _ := Fintype.ofFinite E
  have hf2 : f * 2 ≠ 0 := mul_ne_zero hf two_ne_zero
  have hf2e : f * (2 * e) ≠ 0 := mul_ne_zero hf (mul_ne_zero two_ne_zero (by omega))
  let ι : K →+* E := galoisFieldHomOfDvd hf2 hf2e ⟨e, by ring⟩
  let _ : Algebra K E := RingHom.toAlgebra ι
  have hfinrank : Module.finrank K E = e := by
    have hmul := Module.finrank_mul_finrank (ZMod p₀) K E
    rw [GaloisField.finrank p₀ hf2, GaloisField.finrank p₀ hf2e] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf2) (hmul.trans (by ring))
  let σ := frobeniusConj p₀ f; let τ : E ≃+* E := iterateFrobeniusEquiv E p₀ (f * e)
  have hτ_apply : ∀ x : E, τ x = x ^ (p₀ ^ (f * e)) := iterateFrobeniusEquiv_def E p₀ (f * e)
  have hτ_inv : Function.Involutive τ := fun x ↦ by
    have hcardE : Nat.card E = p₀ ^ (f * e * 2) := by
      rw [GaloisField.card p₀ (f * (2 * e)) hf2e]; congr 1; ring
    exact TauCeti.FiniteField.iterateFrobenius_involutive hcardE x
  have hτ_compat : RingHom.comp ι σ = RingHom.comp τ.toRingHom ι := by
    ext a; change ι (frobeniusConj p₀ f a) = τ (ι a); rw [frobeniusConj_apply, hτ_apply, map_pow]
    obtain ⟨m, rfl⟩ := he_odd
    have hpow_even : ∀ t : ℕ, (ι a) ^ ((p₀ ^ f) ^ (2 * t)) = ι a := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
          have h2 : (p₀ ^ f) ^ (2 * (t + 1)) = (p₀ ^ f) ^ (2 * t) * p₀ ^ f * p₀ ^ f := by
            rw [Nat.mul_add, pow_add, pow_mul, mul_assoc]; ring
          rw [h2, pow_mul, pow_mul, ih, ← map_pow, ← map_pow]
          have hinv := frobeniusConj_frobeniusConj p₀ f a
          simp only [frobeniusConj_apply] at hinv; exact congrArg ι hinv
    have hexp2 : p₀ ^ (f * (2 * m + 1)) = (p₀ ^ f) ^ (2 * m) * p₀ ^ f := by
      rw [mul_add, mul_one, pow_add, pow_mul]
    rw [hexp2, pow_mul, hpow_even m]
  let B : E → E → K := fun x y ↦ Algebra.trace K E (τ x * y)
  have hB_add : ∀ x y₁ y₂ : E, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ ↦ by
    simp [B, mul_add, map_add]
  have hB_smul : ∀ (c : K) (x y : E), B x (c • y) = c * B x y := fun c x y ↦ by
    change Algebra.trace K E (τ x * (ι c * y)) = c * Algebra.trace K E (τ x * y)
    have hcomm : τ x * (ι c * y) = c • (τ x * y) := by
      change τ x * (ι c * y) = ι c * (τ x * y); ring
    rw [hcomm, map_smul, smul_eq_mul]
  have hB_symm : ∀ x y : E, σ (B x y) = B y x := fun x y ↦ by
    change σ (Algebra.trace K E (τ x * y)) = Algebra.trace K E (τ y * x)
    have htr : Algebra.trace K E (τ x * y) = σ.symm (Algebra.trace K E (τ (τ x * y))) :=
      Algebra.trace_eq_of_equiv_equiv σ τ hτ_compat (τ x * y)
    rw [htr, σ.apply_symm_apply, map_mul, hτ_inv x]
    exact congrArg (Algebra.trace K E) (mul_comm x (τ y))
  have hB_nondeg : ∀ x : E, (∀ y : E, B x y = 0) → x = 0 := by
    intro x hx; by_contra hx0
    have hτx0 : τ x ≠ 0 := (map_ne_zero_iff τ τ.injective).mpr hx0
    refine Algebra.trace_ne_zero K E (LinearMap.ext fun z ↦ ?_)
    have h := hx ((τ x)⁻¹ * z)
    simp only [B, ← mul_assoc, mul_inv_cancel₀ hτx0, one_mul] at h; exact h
  obtain ⟨b, hb⟩ :=
    exists_orthonormal_basis_hermitian hf hfinrank B hB_add hB_smul hB_symm hB_nondeg
  set q := p₀ ^ f; let U₁ := (powMonoidHom (q ^ e + 1) : Eˣ →* Eˣ).ker
  let ρ : U₁ →* (E →ₗ[K] E) :=
    { toFun := fun u ↦ LinearMap.mulLeft K (u.1 : E)
      map_one' := by ext z; simp
      map_mul' := fun _ _ ↦ by ext z; simp }
  have hρ_inj : Function.Injective ρ := fun u₁ u₂ h ↦
    Subtype.ext (Units.ext (by simpa [ρ] using LinearMap.congr_fun h 1))
  have hρ_isom : ∀ (u : U₁) (x y : E), B (ρ u x) (ρ u y) = B x y := fun u x y ↦ by
    change Algebra.trace K E (τ ((u.1 : E) * x) * ((u.1 : E) * y)) = Algebra.trace K E (τ x * y)
    have hnorm : τ (u.1 : E) * (u.1 : E) = 1 := by
      have hτu : τ (u.1 : E) = (u.1 : E) ^ (q ^ e) := by rw [hτ_apply]; simp [q, pow_mul]
      rw [hτu, ← pow_succ]; exact congrArg Units.val u.2
    have hassoc : τ ((u.1 : E) * x) * ((u.1 : E) * y) = (τ (u.1 : E) * (u.1 : E)) * (τ x * y) := by
      rw [map_mul]; ring
    rw [hassoc, hnorm, one_mul]
  let φ := unitaryGroupHomOfHermitianAction B hB_add hB_smul hB_symm b hb ρ hρ_isom
  have hφ_inj := unitaryGroupHomOfHermitianAction_injective
    B hB_add hB_smul hB_symm b hb ρ hρ_isom hρ_inj
  have hcardU₁ : Nat.card U₁ = q ^ e + 1 := by
    have hcardE_units : Nat.card Eˣ = (q ^ e + 1) * (q ^ e - 1) := by
      have hcardE : Nat.card E = (q ^ e) ^ 2 := by
        rw [GaloisField.card p₀ (f * (2 * e)) hf2e, show f * (2 * e) = f * e * 2 by ring,
          pow_mul, pow_mul]
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hcardE]
      have hqe : 1 ≤ q ^ e := Nat.one_le_pow e q (pow_pos (Fact.out : p₀.Prime).pos f)
      zify [hqe, show 1 ≤ (q ^ e) ^ 2 by nlinarith]; ring
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    have hord_g : orderOf g = (q ^ e + 1) * (q ^ e - 1) :=
      (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcardE_units
    have hqe_pos : 0 < q ^ e - 1 := by
      have hq : 1 < q := Nat.one_lt_pow hf (Fact.out : p₀.Prime).one_lt
      have hqe1 : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he_pos
      rw [pow_one] at hqe1; omega
    have hord_gen : orderOf (g ^ (q ^ e - 1)) = q ^ e + 1 := by
      rw [orderOf_pow, hord_g, mul_comm, Nat.gcd_eq_right (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ hqe_pos]
    have hmem_gen : g ^ (q ^ e - 1) ∈ U₁ := by
      change (g ^ (q ^ e - 1)) ^ (q ^ e + 1) = 1
      have hexp : (q ^ e - 1) * (q ^ e + 1) = orderOf g := by rw [mul_comm, hord_g]
      rw [← pow_mul, hexp, pow_orderOf_eq_one]
    have hker_eq : U₁ = Subgroup.zpowers (g ^ (q ^ e - 1)) := by
      refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hmem_gen)
      intro x hx; obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      have h1 : (g ^ t) ^ ((q ^ e + 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hx
      rw [← zpow_mul] at h1
      have hdvd_t : ((q ^ e + 1 : ℕ) : ℤ) * ((q ^ e - 1 : ℕ) : ℤ) ∣
          t * ((q ^ e + 1 : ℕ) : ℤ) := by
        norm_cast; rw [← hord_g]; exact orderOf_dvd_iff_zpow_eq_one.mpr h1
      have hdvd_t' : ((q ^ e + 1 : ℕ) : ℤ) * ((q ^ e - 1 : ℕ) : ℤ) ∣
          ((q ^ e + 1 : ℕ) : ℤ) * t := by rwa [mul_comm t] at hdvd_t
      have hdvd_q : ((q ^ e - 1 : ℕ) : ℤ) ∣ t :=
        Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.mpr (by omega)) hdvd_t'
      obtain ⟨s, rfl⟩ := hdvd_q; rw [zpow_mul, zpow_natCast]
      exact Subgroup.mem_zpowers_iff.mpr ⟨s, rfl⟩
    rw [hker_eq, Nat.card_zpowers, hord_gen]
  exact ⟨U₁, inferInstance, inferInstance, inferInstance, φ, hφ_inj, hcardU₁⟩

private theorem exists_inj_unitaryGroup_caseB (p₀ f d' : ℕ) [Fact p₀.Prime] (hf : f ≠ 0)
    (hd'_pos : 1 ≤ d') (hd'_even : Even d') :
    ∃ (C : Type) (_ : Group C) (_ : Finite C) (_ : IsCyclic C)
      (φ : C →* Matrix.unitaryGroup (Fin d') (GaloisField p₀ (f * 2))),
      Function.Injective φ ∧ Nat.card C = (p₀ ^ f) ^ d' - 1 := by
  classical
  let K := GaloisField p₀ (f * 2); let L := GaloisField p₀ (f * d')
  let _ := Fintype.ofFinite L
  obtain ⟨e, rfl⟩ := hd'_even
  have hf2 : f * 2 ≠ 0 := mul_ne_zero hf two_ne_zero
  have hfd' : f * (e + e) ≠ 0 := mul_ne_zero hf (by omega)
  let ι : K →+* L := galoisFieldHomOfDvd hf2 hfd' ⟨e, by ring⟩
  let _ : Algebra K L := RingHom.toAlgebra ι
  have hfinrank_L : Module.finrank K L = e := by
    have hmul := Module.finrank_mul_finrank (ZMod p₀) K L
    rw [GaloisField.finrank p₀ hf2, GaloisField.finrank p₀ hfd'] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hf2) (hmul.trans (by ring))
  have hfinrank_V : Module.finrank K (L × L) = e + e := by rw [Module.finrank_prod, hfinrank_L]
  let σ := frobeniusConj p₀ f; let τ_L : L ≃+* L := iterateFrobeniusEquiv L p₀ f
  have hτ_L_apply : ∀ z : L, τ_L z = z ^ (p₀ ^ f) := iterateFrobeniusEquiv_def L p₀ f
  have hτ_compat : RingHom.comp ι σ = RingHom.comp τ_L.toRingHom ι := by
    ext a; change ι (frobeniusConj p₀ f a) = τ_L (ι a)
    rw [frobeniusConj_apply, hτ_L_apply, map_pow]
  let B : (L × L) → (L × L) → K := fun x y ↦
    Algebra.trace K L (τ_L x.1 * y.2) + σ (Algebra.trace K L (τ_L y.1 * x.2))
  have hB_add : ∀ x y₁ y₂ : L × L, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ ↦ by
    simp only [B, Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]; ring
  have hB_smul : ∀ (c : K) (x y : L × L), B x (c • y) = c * B x y := fun c x y ↦ by
    simp only [B, Prod.smul_fst, Prod.smul_snd]
    have h1 : Algebra.trace K L (τ_L x.1 * (c • y.2)) = c * Algebra.trace K L (τ_L x.1 * y.2) := by
      have hcomm : τ_L x.1 * (c • y.2) = c • (τ_L x.1 * y.2) := by
        change τ_L x.1 * (ι c * y.2) = ι c * (τ_L x.1 * y.2); ring
      rw [hcomm, map_smul, smul_eq_mul]
    have h2 : σ (Algebra.trace K L (τ_L (c • y.1) * x.2)) =
        c * σ (Algebra.trace K L (τ_L y.1 * x.2)) := by
      have hτc : τ_L (c • y.1) = σ c • τ_L y.1 := by
        change τ_L (ι c * y.1) = ι (σ c) * τ_L y.1
        rw [map_mul]; exact congrArg (· * τ_L y.1) (RingHom.congr_fun hτ_compat c).symm
      have hcomm : τ_L (c • y.1) * x.2 = σ c • (τ_L y.1 * x.2) := by
        rw [hτc]; change (ι (σ c) * τ_L y.1) * x.2 = ι (σ c) * (τ_L y.1 * x.2); ring
      have hffc : σ (σ c) = c := frobeniusConj_frobeniusConj p₀ f c
      rw [hcomm, map_smul, smul_eq_mul, map_mul, hffc]
    rw [h1, h2, ← mul_add]
  have hB_symm : ∀ x y : L × L, σ (B x y) = B y x := fun x y ↦ by
    simp only [B, map_add]
    have hff : σ (σ (Algebra.trace K L (τ_L y.1 * x.2))) =
        Algebra.trace K L (τ_L y.1 * x.2) := frobeniusConj_frobeniusConj p₀ f _
    rw [hff, add_comm]
  have hB_nondeg : ∀ x : L × L, (∀ y : L × L, B x y = 0) → x = 0 := fun x hx ↦ by
    have hx1 : x.1 = 0 := by
      by_contra hx1_ne
      have hτx1 : τ_L x.1 ≠ 0 := (map_ne_zero_iff τ_L τ_L.injective).mpr hx1_ne
      refine Algebra.trace_ne_zero K L (LinearMap.ext fun z ↦ ?_)
      have h := hx (0, (τ_L x.1)⁻¹ * z)
      simp only [B, map_zero, zero_mul, ← mul_assoc, mul_inv_cancel₀ hτx1, one_mul, add_zero] at h
      exact h
    have hx2 : x.2 = 0 := by
      by_contra hx2_ne
      refine Algebra.trace_ne_zero K L (LinearMap.ext fun z ↦ ?_)
      have h := hx (τ_L.symm (z * x.2⁻¹), 0)
      simp only [B, mul_zero, map_zero, zero_add, τ_L.apply_symm_apply, mul_assoc,
        inv_mul_cancel₀ hx2_ne, mul_one] at h
      exact σ.injective (h.trans (map_zero σ).symm)
    exact Prod.ext hx1 hx2
  obtain ⟨b, hb⟩ :=
    exists_orthonormal_basis_hermitian hf hfinrank_V B hB_add hB_smul hB_symm hB_nondeg
  let ρ : Lˣ →* ((L × L) →ₗ[K] (L × L)) :=
    { toFun := fun u ↦
        { toFun := fun x ↦ ((u : L) * x.1, (τ_L (u : L))⁻¹ * x.2)
          map_add' := fun _ _ ↦ Prod.ext (mul_add _ _ _) (mul_add _ _ _)
          map_smul' := fun c x ↦ Prod.ext
            (by change (u : L) * (ι c * x.1) = ι c * ((u : L) * x.1); ring)
            (by change (τ_L (u : L))⁻¹ * (ι c * x.2) = ι c * ((τ_L (u : L))⁻¹ * x.2); ring) }
      map_one' := by ext x <;> simp
      map_mul' := fun _ _ ↦ by ext x <;> simp [map_mul, mul_comm, mul_left_comm] }
  have hρ_inj : Function.Injective ρ := fun u₁ u₂ h ↦
    Units.ext (by simpa [ρ] using congrArg Prod.fst (LinearMap.congr_fun h (1, 0)))
  have hρ_isom : ∀ (u : Lˣ) (x y : L × L), B (ρ u x) (ρ u y) = B x y := fun u x y ↦ by
    have hu0 : τ_L (u : L) ≠ 0 := (map_ne_zero_iff τ_L τ_L.injective).mpr u.ne_zero
    have hterm1 : τ_L ((u : L) * x.1) * ((τ_L (u : L))⁻¹ * y.2) = τ_L x.1 * y.2 := by
      rw [map_mul]; calc (τ_L (u : L) * τ_L x.1) * ((τ_L (u : L))⁻¹ * y.2)
          = (τ_L (u : L) * (τ_L (u : L))⁻¹) * (τ_L x.1 * y.2) := by ring
        _ = τ_L x.1 * y.2 := by rw [mul_inv_cancel₀ hu0, one_mul]
    have hterm2 : τ_L ((u : L) * y.1) * ((τ_L (u : L))⁻¹ * x.2) = τ_L y.1 * x.2 := by
      rw [map_mul]; calc (τ_L (u : L) * τ_L y.1) * ((τ_L (u : L))⁻¹ * x.2)
          = (τ_L (u : L) * (τ_L (u : L))⁻¹) * (τ_L y.1 * x.2) := by ring
        _ = τ_L y.1 * x.2 := by rw [mul_inv_cancel₀ hu0, one_mul]
    simp only [B, ρ, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      hterm1, hterm2]
  let φ := unitaryGroupHomOfHermitianAction B hB_add hB_smul hB_symm b hb ρ hρ_isom
  have hφ_inj := unitaryGroupHomOfHermitianAction_injective
    B hB_add hB_smul hB_symm b hb ρ hρ_isom hρ_inj
  have hcardL : Nat.card Lˣ = (p₀ ^ f) ^ (e + e) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      GaloisField.card p₀ (f * (e + e)) hfd', pow_mul]
  exact ⟨Lˣ, inferInstance, inferInstance, inferInstance, φ, hφ_inj, hcardL⟩

private theorem multiplicity_finset_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (g : ι → ℕ) (hg : ∀ i ∈ s, g i ≠ 0) :
    multiplicity p (∏ i ∈ s, g i) = ∑ i ∈ s, multiplicity p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.multiplicity_mul (hg a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem padicValNat_natCard_unitaryGroup_of_block_val (n p p₀ f m v_block : ℕ)
    [Fact p.Prime] [Fact p₀.Prime] (hp_ne : p ≠ p₀) (hf : f ≠ 0) (hm_pos : 1 ≤ m)
    (hterm : ∀ i ∈ Finset.Icc 1 n,
      padicValNat p (if i % 2 = 0 then (p₀ ^ f) ^ i - 1 else (p₀ ^ f) ^ i + 1) =
        if m ∣ i then v_block + padicValNat p (i / m) else 0) :
    padicValNat p (Nat.card (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))) =
      (n / m) * v_block + padicValNat p (n / m).factorial := by
  have hp : p.Prime := Fact.out
  have hp₀ : p₀.Prime := Fact.out
  set q := p₀ ^ f
  have hq : 2 ≤ q := Nat.succ_le_of_lt (Nat.one_lt_pow hf hp₀.one_lt)
  have hnot_dvd_q : ¬ p ∣ q := fun hpq ↦
    hp_ne ((Nat.prime_dvd_prime_iff_eq hp hp₀).mp (hp.dvd_of_dvd_pow hpq))
  rw [natCard_unitaryGroup n p₀ f hf]
  have hterm_ne : ∀ i ∈ Finset.Icc 1 n, (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1) ≠ 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    split_ifs
    · exact Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by omega : 1 < q) (by omega))
    · positivity
  have hprod_ne : (∏ i ∈ Finset.Icc 1 n, (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hterm_ne
  have hmul_val : padicValNat p
      (q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1)) =
      (n * (n - 1) / 2) * padicValNat p q +
        ∑ i ∈ Finset.Icc 1 n, padicValNat p (if i % 2 = 0 then q ^ i - 1 else q ^ i + 1) := by
    simp only [Nat.padicValNat_def]
    rw [Nat.multiplicity_mul (pow_ne_zero _ (by omega)) hprod_ne,
      Nat.multiplicity_pow q (n * (n - 1) / 2), multiplicity_finset_prod p _ _ hterm_ne]
  rw [hmul_val]
  have hq0 : padicValNat p q = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnot_dvd_q
  rw [hq0, mul_zero, zero_add, Finset.sum_congr rfl hterm]
  let k := n / m
  have hbij : ∑ i ∈ Finset.Icc 1 n, (if m ∣ i then v_block + padicValNat p (i / m) else 0) =
      ∑ s ∈ Finset.Icc 1 k, (v_block + padicValNat p s) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ ↦ i / m)
      (fun i hi ↦ ?_) (fun _ hi₁ _ hi₂ hdiv ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    · have hi' := Finset.mem_filter.mp hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi'.1).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi'.1).2
      obtain ⟨s, rfl⟩ := hi'.2
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < m)]
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < m * s),
        (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hin)⟩
    · obtain ⟨_, hmi₁⟩ := Finset.mem_filter.mp hi₁; obtain ⟨_, hmi₂⟩ := Finset.mem_filter.mp hi₂
      rw [← Nat.mul_div_cancel' hmi₁, ← Nat.mul_div_cancel' hmi₂, hdiv]
    · obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
      refine ⟨m * s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hs1,
        (mul_comm m s) ▸ (Nat.le_div_iff_mul_le (by omega)).mp hsk⟩, dvd_mul_right m s⟩,
        Nat.mul_div_cancel_left s (by omega)⟩
  rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    smul_eq_mul]; congr 1
  have hfact_prod : k.factorial = ∏ s ∈ Finset.Icc 1 k, s := by
    generalize k = k_num
    induction k_num with
    | zero => simp
    | succ k_num ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ← ih, Nat.factorial_succ, mul_comm]
  rw [hfact_prod]; simp only [Nat.padicValNat_def]
  exact (multiplicity_finset_prod p (Finset.Icc 1 k) (fun s ↦ s) fun s hs ↦ by
    have hs1 : 1 ≤ s := (Finset.mem_Icc (α := ℕ).mp hs).1; omega).symm

/-- **Weir (1955), p. 532**: for $p \ge 5$ prime, $q = p_0^f$ ($p_0$ prime, $f \ne 0$, $p \ne p_0$),
and $n \in \mathbb{N}$, every Sylow $p$-subgroup of
`Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2))` is isomorphic to a finite direct product
of iterated cyclic wreath towers `CyclicWreathTower p r (j i)`. -/
theorem exists_sylow_unitaryGroup_mulEquiv_pi_cyclicWreathTower_of_coprime
    (n p p₀ f : ℕ) [Fact p.Prime] [Fact p₀.Prime] (hp5 : 5 ≤ p) (hp_ne : p ≠ p₀) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))) :
    ∃ (ι : Type) (_ : Fintype ι) (r j : ι → ℕ),
      Nonempty (S ≃* ((i : ι) → CyclicWreathTower p (r i) (j i))) := by
  have hp : p.Prime := Fact.out; have hp₀ : p₀.Prime := Fact.out
  have hp_ne_two : p ≠ 2 := by omega
  set q := p₀ ^ f; have hq : 2 ≤ q := Nat.succ_le_of_lt (Nat.one_lt_pow hf hp₀.one_lt)
  have hnot_dvd_q : ¬ p ∣ q := fun hpq ↦
    hp_ne ((Nat.prime_dvd_prime_iff_eq hp hp₀).mp (hp.dvd_of_dvd_pow hpq))
  have hq_zmod_ne : (q : ZMod p) ≠ 0 := fun h0 ↦
    hnot_dvd_q ((ZMod.natCast_eq_zero_iff q p).mp h0)
  let uq : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq_zmod_ne
  set d := orderOf uq; have hd_pos : 1 ≤ d := orderOf_pos uq
  have hd_iff : ∀ m : ℕ, 1 ≤ m → (p ∣ q ^ m - 1 ↔ d ∣ m) := fun m hm ↦ by
    have hq_m : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hq_m, Nat.cast_pow, Nat.cast_one, sub_eq_zero]
    have hpow : (q : ZMod p) ^ m = 1 ↔ uq ^ m = 1 := by
      rw [← Units.val_eq_one, Units.val_pow_eq_pow_val]; rfl
    rw [hpow, orderOf_dvd_iff_pow_eq_one]
  by_cases hcaseA : Even d ∧ Odd (d / 2)
  · obtain ⟨hd_even, he_odd⟩ := hcaseA
    set e := d / 2; have hd_eq : d = 2 * e := (Nat.mul_div_cancel' hd_even.two_dvd).symm
    have he_pos : 1 ≤ e := by
      rcases eq_or_ne e 0 with he0 | hene
      · rw [he0, mul_zero] at hd_eq; omega
      · exact Nat.one_le_iff_ne_zero.mpr hene
    have hdvd_e : p ∣ q ^ e + 1 := by
      have h2e : p ∣ q ^ (2 * e) - 1 := (hd_iff (2 * e) (by omega)).mpr (hd_eq ▸ dvd_rfl)
      have hprod : q ^ (2 * e) - 1 = (q ^ e + 1) * (q ^ e - 1) := by
        rw [mul_comm 2 e, pow_mul]; simpa using Nat.sq_sub_sq (q ^ e) 1
      rw [hprod] at h2e
      rcases hp.dvd_mul.mp h2e with h1 | h2
      · exact h1
      · have hle : d ≤ e := Nat.le_of_dvd he_pos ((hd_iff e he_pos).mp h2); omega
    obtain ⟨C, _, _, _, φ_block, hφ_inj, hC_card⟩ :=
      exists_inj_unitaryGroup_caseA p₀ f e hf he_pos he_odd
    set k := n / e; have hke : k * e ≤ n := Nat.div_mul_le_self n e
    let ψ_block := wreathProductToUnitaryGroupHom (k := k) φ_block hke
    have hψ_block_inj := wreathProductToUnitaryGroupHom_injective he_pos hφ_inj hke
    obtain ⟨ι, _, j, ψ_tower, hψ_tower_inj, hψ_tower_card⟩ :=
      exists_inj_pi_cyclicWreathTower_wreathProduct_fin p C k
    let ψ := ψ_block.comp ψ_tower
    have hψ_inj : Function.Injective ψ := hψ_block_inj.comp hψ_tower_inj
    have hval_n := padicValNat_natCard_unitaryGroup_of_block_val n p p₀ f e
      (padicValNat p (q ^ e + 1)) hp_ne hf he_pos fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        by_cases heven : i % 2 = 0
        · simp only [heven, ↓reduceIte]
          by_cases hei : e ∣ i
          · simp only [hei, ↓reduceIte]
            obtain ⟨t, rfl⟩ := hei
            have h2i : 2 ∣ e * t := Nat.dvd_of_mod_eq_zero heven
            obtain ⟨s, hs⟩ := (Nat.Prime.dvd_mul Nat.prime_two).mp h2i |>.resolve_left
              (fun h2e ↦ he_odd.not_two_dvd_nat h2e)
            subst hs
            have h2e_i : 2 * e ∣ e * (2 * s) := ⟨s, by ring⟩
            have h2e_dvd : p ∣ q ^ (2 * e) - 1 := (hd_iff (2 * e) (by omega)).mpr (hd_eq ▸ dvd_rfl)
            have h2e_lte : Nat.lteModulus p ∣ q ^ (2 * e) - 1 := by
              rwa [Nat.lteModulus_of_ne_two hp_ne_two]
            rw [Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one hp hq hi1
              h2e_lte h2e_i,
              ← Nat.padicValNat_pow_add_one_eq_padicValNat_pow_two_mul_sub_one hp hp_ne_two hdvd_e]
            congr 1
            have hdiv : e * (2 * s) / (2 * e) = s := by
              rw [show e * (2 * s) = (2 * e) * s by ring,
                Nat.mul_div_cancel_left _ (by omega : 0 < 2 * e)]
            rw [hdiv, Nat.mul_div_cancel_left _ (by omega : 0 < e)]
            by_cases hs0 : s = 0
            · subst hs0; simp
            · simp only [Nat.padicValNat_def]; rw [Nat.multiplicity_mul two_ne_zero hs0]
              have hp2 : multiplicity p 2 = 0 := multiplicity_eq_zero_of_not_dvd fun hp2 ↦
                hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
              rw [hp2, zero_add]
          · simp only [hei, ↓reduceIte]
            have hnot_d : ¬ d ∣ i := fun hdi ↦ hei (dvd_trans (hd_eq ▸ dvd_mul_left e 2) hdi)
            rw [Nat.padicValNat_def]
            exact multiplicity_eq_zero_of_not_dvd (mt (hd_iff i hi1).mp hnot_d)
        · simp only [heven, ↓reduceIte]
          have hodd_i : Odd i := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp heven)
          by_cases hei : e ∣ i
          · simp only [hei, ↓reduceIte]
            obtain ⟨t, rfl⟩ := hei
            rw [Nat.mul_div_cancel_left _ (by omega : 0 < e), pow_mul,
              Nat.padicValNat_pow_add_one_of_dvd_add_one hp hdvd_e (Nat.odd_mul.mp hodd_i).2]
          · simp only [hei, ↓reduceIte]
            have hnot_p : ¬ p ∣ q ^ i + 1 := by
              intro hpm
              have h2m : p ∣ q ^ (2 * i) - 1 := by
                have hprod : q ^ (2 * i) - 1 = (q ^ i + 1) * (q ^ i - 1) := by
                  rw [mul_comm 2 i, pow_mul]; simpa using Nat.sq_sub_sq (q ^ i) 1
                rw [hprod]; exact dvd_mul_of_dvd_left hpm _
              obtain ⟨t, ht⟩ := (hd_iff (2 * i) (by omega)).mp h2m
              have h2 : 2 * i = 2 * (e * t) := by rw [ht, hd_eq]; ring
              exact hei ⟨t, by omega⟩
            rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnot_p
    have hcard_eq : Nat.card ((i : ι) → CyclicWreathTower p (padicValNat p (Nat.card C)) (j i)) =
        p ^ (Nat.card (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))).factorization p := by
      rw [hψ_tower_card, hC_card, Nat.factorization_def _ hp, ← Nat.padicValNat_def, hval_n]
    let P₀ := Sylow.ofCard ψ.range
      (by rwa [Nat.card_congr (MonoidHom.ofInjective hψ_inj).toEquiv.symm])
    exact ⟨ι, inferInstance, fun _ ↦ padicValNat p (Nat.card C), j,
      ⟨(S.equiv P₀).trans (MonoidHom.ofInjective hψ_inj).symm⟩⟩
  · set d' := if Odd d then 2 * d else d
    have hd'_even : Even d' := by
      dsimp only [d']; split_ifs with hd_odd
      · exact even_two_mul d
      · exact Nat.not_odd_iff_even.mp hd_odd
    have hd'_pos : 1 ≤ d' := by dsimp only [d']; split_ifs <;> omega
    have hdvd_sub : ∀ m : ℕ, 1 ≤ m → Even m → (p ∣ q ^ m - 1 ↔ d' ∣ m) := by
      intro m hm hm_even
      rw [hd_iff m hm]
      dsimp only [d']; split_ifs with hd_odd
      · constructor
        · intro hdm
          obtain ⟨t, rfl⟩ := hdm
          obtain ⟨s, rfl⟩ := (Nat.even_mul.mp hm_even).resolve_left
            (fun hde ↦ Nat.not_even_iff_odd.mpr hd_odd hde)
          exact ⟨s, by ring⟩
        · exact dvd_trans ⟨2, by ring⟩
      · exact Iff.rfl
    have hndvd_add : ∀ m : ℕ, 1 ≤ m → Odd m → ¬ p ∣ q ^ m + 1 := by
      intro m hm hm_odd hpm
      have h2m : p ∣ q ^ (2 * m) - 1 := by
        have hprod : q ^ (2 * m) - 1 = (q ^ m + 1) * (q ^ m - 1) := by
          rw [mul_comm 2 m, pow_mul]; simpa using Nat.sq_sub_sq (q ^ m) 1
        rw [hprod]; exact dvd_mul_of_dvd_left hpm _
      have hd_2m : d ∣ 2 * m := (hd_iff (2 * m) (by omega)).mp h2m
      by_cases hd_odd : Odd d
      · have hd_m : d ∣ m := by
          obtain ⟨t, ht⟩ := hd_2m
          have h2dt : Even (d * t) := ⟨m, by omega⟩
          obtain ⟨s, rfl⟩ := (Nat.even_mul.mp h2dt).resolve_left
            (fun hde ↦ Nat.not_even_iff_odd.mpr hd_odd hde)
          exact ⟨s, by linarith⟩
        have hsub : p ∣ q ^ m - 1 := (hd_iff m hm).mpr hd_m
        have h2 : p ∣ (q ^ m + 1) - (q ^ m - 1) := Nat.dvd_sub hpm hsub
        have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
        rw [show (q ^ m + 1) - (q ^ m - 1) = 2 by omega] at h2
        exact hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · have hd_even : Even d := Nat.not_odd_iff_even.mp hd_odd
        have hhalf_even : Even (d / 2) :=
          Nat.not_odd_iff_even.mp fun hodd ↦ hcaseA ⟨hd_even, hodd⟩
        have h4d : 4 ∣ d := by
          obtain ⟨a, ha⟩ := hd_even; obtain ⟨b, hb⟩ := hhalf_even; exact ⟨b, by omega⟩
        have h2m_even : 2 ∣ m := by
          obtain ⟨c, hc⟩ := h4d; obtain ⟨t, ht⟩ := hd_2m; rw [hc] at ht; exact ⟨c * t, by linarith⟩
        exact hm_odd.not_two_dvd_nat h2m_even
    obtain ⟨C, _, _, _, φ_block, hφ_inj, hC_card⟩ :=
      exists_inj_unitaryGroup_caseB p₀ f d' hf hd'_pos hd'_even
    set k := n / d'
    have hkd' : k * d' ≤ n := Nat.div_mul_le_self n d'
    let ψ_block := wreathProductToUnitaryGroupHom (k := k) φ_block hkd'
    have hψ_block_inj := wreathProductToUnitaryGroupHom_injective hd'_pos hφ_inj hkd'
    obtain ⟨ι, _, j, ψ_tower, hψ_tower_inj, hψ_tower_card⟩ :=
      exists_inj_pi_cyclicWreathTower_wreathProduct_fin p C k
    let ψ := ψ_block.comp ψ_tower
    have hψ_inj : Function.Injective ψ := hψ_block_inj.comp hψ_tower_inj
    have hd'_dvd : p ∣ q ^ d' - 1 := (hdvd_sub d' hd'_pos hd'_even).mpr dvd_rfl
    have hd'_lte : Nat.lteModulus p ∣ q ^ d' - 1 := by rwa [Nat.lteModulus_of_ne_two hp_ne_two]
    have hval_n := padicValNat_natCard_unitaryGroup_of_block_val n p p₀ f d'
      (padicValNat p (q ^ d' - 1)) hp_ne hf hd'_pos fun i hi ↦ by
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        by_cases heven : i % 2 = 0
        · simp only [heven, ↓reduceIte]
          by_cases hd'i : d' ∣ i
          · simp only [hd'i, ↓reduceIte]
            exact Nat.padicValNat_pow_sub_one_of_lteModulus_dvd_pow_sub_one hp hq hi1
              hd'_lte hd'i
          · simp only [hd'i, ↓reduceIte]
            rw [Nat.padicValNat_def]
            exact multiplicity_eq_zero_of_not_dvd
              (mt (hdvd_sub i hi1 (Nat.even_iff.mpr heven)).mp hd'i)
        · simp only [heven, ↓reduceIte]
          have hodd_i : Odd i := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp heven)
          have hnot_d' : ¬ d' ∣ i := fun h ↦
            hodd_i.not_two_dvd_nat (dvd_trans hd'_even.two_dvd h)
          simp only [hnot_d', ↓reduceIte]
          rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd (hndvd_add i hi1 hodd_i)
    have hcard_eq : Nat.card ((i : ι) → CyclicWreathTower p (padicValNat p (Nat.card C)) (j i)) =
        p ^ (Nat.card (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))).factorization p := by
      rw [hψ_tower_card, hC_card, Nat.factorization_def _ hp, ← Nat.padicValNat_def, hval_n]
    let P₀ := Sylow.ofCard ψ.range
      (by rwa [Nat.card_congr (MonoidHom.ofInjective hψ_inj).toEquiv.symm])
    exact ⟨ι, inferInstance, fun _ ↦ padicValNat p (Nat.card C), j,
      ⟨(S.equiv P₀).trans (MonoidHom.ofInjective hψ_inj).symm⟩⟩

/-- **Main Theorem (Theorem 1.2 of `arXiv:2412.02195`, coprime characteristic, Thompson
subgroup)**: for any prime $p \ge 5$, any prime $p_0 \ne p$, any $f \ne 0$, any $n \in \mathbb{N}$,
and any Sylow $p$-subgroup $S$ of `Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2))`, the
Thompson subgroup $J(S)$ is elementary abelian. -/
theorem thompsonSubgroup_isElemAbelian_sylow_unitaryGroup_of_coprime
    (n p p₀ f : ℕ) [Fact p.Prime] [Fact p₀.Prime] (hp5 : 5 ≤ p) (hp_ne : p ≠ p₀) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))) :
    (Subgroup.thompsonSubgroup p S).IsElemAbelian p := by
  have hp : p.Prime := Fact.out; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨ι, _, r, j, ⟨e⟩⟩ :=
    exists_sylow_unitaryGroup_mulEquiv_pi_cyclicWreathTower_of_coprime n p p₀ f hp5 hp_ne hf S
  have hdom := thompsonSubgroup_isElemAbelian_pi_cyclicWreathTower p hp_odd r j
  have hmap := hdom.map e.symm.toMonoidHom
  rw [Subgroup.map_equiv_thompsonSubgroup] at hmap; exact hmap

/-- **Main Theorem (Theorem 1.2 of `arXiv:2412.02195`, coprime characteristic, Oliver's
conjecture)**: for any prime $p \ge 5$, any prime $p_0 \ne p$, any $f \ne 0$, any $n \in
\mathbb{N}$, and any Sylow $p$-subgroup $S$ of
`Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2))`, Oliver's $p$-group conjecture
$J(S) \le \mathfrak{X}(S)$ holds. -/
theorem thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup_of_coprime
    (n p p₀ f : ℕ) [Fact p.Prime] [Fact p₀.Prime] (hp5 : 5 ≤ p) (hp_ne : p ≠ p₀) (hf : f ≠ 0)
    (S : Sylow p (Matrix.unitaryGroup (Fin n) (GaloisField p₀ (f * 2)))) :
    Subgroup.thompsonSubgroup p S ≤ Subgroup.oliverSubgroup p S := by
  have hp : p.Prime := Fact.out; have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  exact Subgroup.thompsonSubgroup_le_oliverSubgroup_of_isElemAbelian hp_odd
    (thompsonSubgroup_isElemAbelian_sylow_unitaryGroup_of_coprime n p p₀ f hp5 hp_ne hf S)

end CoprimeUnitary
end Papers.arxiv_2412_02195
