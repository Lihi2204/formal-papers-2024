module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Graff, "Homotopy braid groups are
   torsion-free", arXiv:2405.04422 (v1), https://arxiv.org/abs/2405.04422 (DOI:
   https://doi.org/10.1093/imrn/rnaf275). Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HomotopyBraid.ArrowCalculus

import Mathlib.GroupTheory.Perm.Fin

/-!
# Characterization of Torsion in Homotopy Braid Groups

This module formalizes Section 2.1 ("A characterization of torsion") of Graff's paper on torsion
in homotopy braid groups (`Homotopybraidtorsion.tex`) in Lean with
standard axioms:

1. **Cyclic conjugation of $w$-tree products (`lambda_conj_wTreeProd`)**: conjugating a product of
   $w$-trees all having head `k` by `lambda n` produces a product of $w$-trees all having head
   `TauCeti.BraidGroup.cyclicShiftPerm n k`.
2. **Head-splitting decomposition (`wTreeProd_head_decomp`)**: any product of $w$-trees with heads
   at least `k` factors as a product of $w$-trees with head `k` followed by a product of $w$-trees
   with head strictly greater than `k`.
3. **Normal form for $n$-cycle homotopy welded braids (`isConj_wTreeProd_mul_lambda_of_isNCycle`)**:
   every `β : HomotopyWeldedBraidGroup n` whose strand permutation `permHom n β` is an $n$-cycle is
   conjugate to `WTree.surgeryProd F * lambda n` for a list `F` of $w$-trees all having head on
   the last strand (`n - 1`).
4. **Pure torsion-freeness (`pureHomotopyBraid_isMulTorsionFree`)**: the pure homotopy braid group
   `HomotopyBraidGroup.pureSubgroup n` is torsion-free (`IsMulTorsionFree`).
5. **Reduction to prime strand counts (`exists_prime_orderOf_eq_of_not_isMulTorsionFree`)**: if
   `HomotopyBraidGroup n` has torsion, then for some prime `p ≤ n`, `HomotopyBraidGroup p` has an
   element of exact order `p`.
6. **Conjugacy characterization of torsion**:
   `not_isMulTorsionFree_iff_exists_prime_isConj_lambda` proves `HomotopyBraidGroup n` has
   torsion iff for some prime `p ≤ n`, `HomotopyWeldedBraidGroup.lambda p` is conjugate in
   `HomotopyWeldedBraidGroup p` to a classical homotopy braid `ofHomotopyBraid p b`.

## Convention match

In `Homotopybraidtorsion.tex`, Graff indexes strands `1, ..., n` and
defines $\lambda_n = \rho_1 \cdots \rho_{n-1}$ with top-to-bottom permutation
$\tau_n = (n\ \dots\ 2\ 1)$ sending $k \mapsto k - 1 \pmod n$, so $\tau_n^{-1}$ sends
$k \mapsto k + 1 \pmod n$. In our 0-indexed Lean/Mathlib formalization with left-composition
multiplication `(f * g) x = f (g x)`, `HomotopyWeldedBraidGroup.permHom n (lambda n)` equals
`TauCeti.BraidGroup.cyclicShiftPerm n = finRotate n`, sending `k ↦ (k + 1) % n`, which matches
Graff's $\tau_n^{-1}$.

## Main declarations

- `HomotopyWeldedBraidGroup.lambda_conj_wTreeProd`: cyclic conjugation of $w$-tree products by
  `lambda n`.
- `HomotopyWeldedBraidGroup.wTreeProd_head_decomp`: head-splitting decomposition of $w$-tree
  products with heads `≥ k`.
- `HomotopyWeldedBraidGroup.isConj_wTreeProd_mul_lambda_of_isNCycle`: normal form up to conjugacy
  for homotopy welded braids with $n$-cycle permutation.
- `HomotopyBraidGroup.pureHomotopyBraid_isMulTorsionFree`: torsion-freeness of `pureSubgroup n`.
- `HomotopyBraidGroup.exists_prime_orderOf_eq_of_not_isMulTorsionFree`: prime-order reduction for
  torsion in `HomotopyBraidGroup n`.
- `HomotopyBraidGroup.not_isMulTorsionFree_iff_exists_prime_isConj_lambda`: characterization of
  torsion in `HomotopyBraidGroup n` via conjugacy to `lambda p` in `HomotopyWeldedBraidGroup p`.
- `HomotopyWeldedBraidGroup.isConj_wTreeProd_mul_lambda_sigma_three`: non-vacuity witness on `3`
  strands for `sigma 0 * sigma 1`.

## Source correspondence

- `Homotopybraidtorsion.tex`:
  - Lemma 2.1 (`\label{lemweldedtreeconj}`):
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.lambda_conj_wTreeProd`.
  - Claim 2.3 (`\label{claimarrowdecompo}`):
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.wTreeProd_head_decomp`.
  - Lemma 2.2 (`\label{lemtorsionweldedniceform}`):
    `Papers.arxiv_2405_04422.HomotopyWeldedBraidGroup.isConj_wTreeProd_mul_lambda_of_isNCycle`.
  - Proposition 2.4 (`\label{prophPntorsionfree}`):
    `Papers.arxiv_2405_04422.HomotopyBraidGroup.pureHomotopyBraid_isMulTorsionFree`.
  - Lemma 2.5 (`\label{lemtorsionorder}`):
    `Papers.arxiv_2405_04422.HomotopyBraidGroup.exists_prime_orderOf_eq_of_not_isMulTorsionFree`.
  - Lemma 2.6 (`\label{lemtorsionweldedconj}`):
    `HomotopyBraidGroup.not_isMulTorsionFree_iff_exists_prime_isConj_lambda`.
-/

public section

namespace Papers.arxiv_2405_04422

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup

private lemma finRotate_eq_cyclicShiftPerm (n : ℕ) :
    finRotate n = TauCeti.BraidGroup.cyclicShiftPerm n := by
  ext x
  cases n with
  | zero => exact x.elim0
  | succ m =>
    rw [coe_finRotate, TauCeti.BraidGroup.val_cyclicShiftPerm_apply]
    by_cases hx : x = Fin.last m
    · subst hx; simp [Fin.val_last]
    · have hlt : x.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp x.2)
        (fun h ↦ hx (Fin.ext (h.trans (Fin.val_last m).symm)))
      simp [hx, Nat.mod_eq_of_lt (show x.1 + 1 < m + 1 by omega)]

private lemma val_cyclicShiftPerm_pow (n r : ℕ) (k : Fin n) :
    ((TauCeti.BraidGroup.cyclicShiftPerm n ^ r) k : ℕ) = (k.1 + r) % n := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt k.2]
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.BraidGroup.val_cyclicShiftPerm_apply, ih,
      Nat.mod_add_mod, add_assoc]

/-! ### 1. Arrow Calculus Conjugation and Normal Form -/

section WeldedNormalForm

/-- Conjugating a surgery product of $w$-trees all having head `k` by `lambda n` yields a surgery
product of $w$-trees all having head `TauCeti.BraidGroup.cyclicShiftPerm n k`. -/
theorem lambda_conj_wTreeProd {n : ℕ} {k : Fin n} (F : List (WTree n))
    (hF : ∀ T ∈ F, T.head = k) :
    ∃ F' : List (WTree n),
      (∀ T ∈ F', T.head = TauCeti.BraidGroup.cyclicShiftPerm n k) ∧
        lambda n * WTree.surgeryProd F * (lambda n)⁻¹ = WTree.surgeryProd F' :=
  ⟨F.map (WTree.mapPerm (TauCeti.BraidGroup.cyclicShiftPerm n)),
    WTree.forall_head_map_cyclicShift hF, WTree.lambda_conj_surgeryProd F⟩

/-- Head-splitting decomposition: any surgery product of $w$-trees with heads `≥ k` factors as
`WTree.surgeryProd F' * WTree.surgeryProd F''`, where every tree in `F'` has head `k` and every
tree in `F''` has head strictly greater than `k`. -/
theorem wTreeProd_head_decomp {n : ℕ} (k : Fin n) (F : List (WTree n))
    (hF : ∀ T ∈ F, k ≤ T.head) :
    ∃ F' F'' : List (WTree n),
      (∀ T ∈ F', T.head = k) ∧
      (∀ T ∈ F'', k < T.head) ∧
      WTree.surgeryProd F = WTree.surgeryProd F' * WTree.surgeryProd F'' := by
  obtain ⟨F', F'', hF', hF'', hsplit⟩ :=
    WTree.exists_head_split_surgeryProd (fun i ↦ k ≤ i) k F hF
  exact ⟨F', F'', hF', fun T hT ↦ lt_of_le_of_ne (hF'' T hT).1 (hF'' T hT).2.symm, hsplit⟩

/-- Normal form up to conjugacy for $n$-cycle homotopy welded braids: any `β` whose strand
permutation is an $n$-cycle is conjugate in `HomotopyWeldedBraidGroup n` to
`WTree.surgeryProd F * lambda n` for a list `F` of $w$-trees all having head `n - 1`. -/
theorem isConj_wTreeProd_mul_lambda_of_isNCycle {n : ℕ} {β : HomotopyWeldedBraidGroup n}
    (hcyc : (permHom n β).IsCycle) (hcard : (permHom n β).support.card = n) :
    ∃ F : List (WTree n),
      (∀ T ∈ F, T.head.1 = n - 1) ∧ IsConj β (WTree.surgeryProd F * lambda n) := by
  have hn2 : 2 ≤ n := hcard ▸ hcyc.two_le_card_support
  have hcyc_shift : (TauCeti.BraidGroup.cyclicShiftPerm n).IsCycle :=
    finRotate_eq_cyclicShiftPerm n ▸ isCycle_finRotate_of_le hn2
  have hcard_shift : (TauCeti.BraidGroup.cyclicShiftPerm n).support.card = n := by
    rw [← finRotate_eq_cyclicShiftPerm n, support_finRotate_of_le hn2, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨σ, hσ⟩ := isConj_iff.mp (hcyc.isConj hcyc_shift (hcard.trans hcard_shift.symm))
  set β₁ : HomotopyWeldedBraidGroup n := ofPerm n σ * β * (ofPerm n σ)⁻¹
  have hconj₁ : IsConj β β₁ := isConj_iff.mpr ⟨ofPerm n σ, rfl⟩
  have hperm₁ : permHom n β₁ = TauCeti.BraidGroup.cyclicShiftPerm n := by
    simp only [β₁, map_mul, map_inv, permHom_ofPerm, hσ]
  have hpure : β₁ * (lambda n)⁻¹ ∈ pureSubgroup n := by
    rw [mem_pureSubgroup_iff, map_mul, map_inv, hperm₁, permHom_lambda, mul_inv_cancel]
  obtain ⟨F₀, _, hF₀⟩ := WTree.exists_arrowProd_of_mem_pureSubgroup hpure
  have hβ₁ : β₁ = WTree.surgeryProd F₀ * lambda n := eq_mul_of_mul_inv_eq hF₀
  have hstep : ∀ k : ℕ, k < n →
      ∃ F : List (WTree n),
        (∀ T ∈ F, k ≤ T.head.1) ∧ IsConj β (WTree.surgeryProd F * lambda n) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨F₀, fun _ _ ↦ Nat.zero_le _, hβ₁ ▸ hconj₁⟩
    | succ k ih =>
      intro hksucc
      obtain ⟨F, hF, hconjF⟩ := ih (Nat.lt_of_succ_lt hksucc)
      let kFin : Fin n := ⟨k, Nat.lt_of_succ_lt hksucc⟩
      obtain ⟨F', F'', hF', hF'', hsplit⟩ := wTreeProd_head_decomp kFin F fun T hT ↦ hF T hT
      obtain ⟨F''', hF''', hconj_lam⟩ := lambda_conj_wTreeProd F' hF'
      refine ⟨F'' ++ F''', fun T hT ↦ ?_, ?_⟩
      · rcases List.mem_append.mp hT with hT'' | hT'''
        · exact hF'' T hT''
        · have hhead := congrArg Fin.val (hF''' T hT''')
          rw [TauCeti.BraidGroup.val_cyclicShiftPerm_apply, Nat.mod_eq_of_lt hksucc] at hhead
          omega
      · have hconj_step :
            WTree.surgeryProd (F'' ++ F''') * lambda n =
              (WTree.surgeryProd F')⁻¹ * (WTree.surgeryProd F * lambda n) *
                WTree.surgeryProd F' := by
          calc WTree.surgeryProd (F'' ++ F''') * lambda n
              = WTree.surgeryProd F'' * (lambda n * WTree.surgeryProd F' * (lambda n)⁻¹) *
                  lambda n := by
                rw [WTree.surgeryProd_append, hconj_lam]
            _ = (WTree.surgeryProd F')⁻¹ * (WTree.surgeryProd F' * WTree.surgeryProd F'' *
                  lambda n) * WTree.surgeryProd F' := by
                group
            _ = (WTree.surgeryProd F')⁻¹ * (WTree.surgeryProd F * lambda n) *
                  WTree.surgeryProd F' := by
                rw [hsplit]
        exact hconjF.trans (isConj_iff.mpr ⟨(WTree.surgeryProd F')⁻¹, by
          rw [inv_inv, hconj_step]⟩)
  obtain ⟨F, hF, hconj⟩ := hstep (n - 1) (Nat.sub_lt (by omega) Nat.one_pos)
  exact ⟨F, fun T hT ↦ by have := hF T hT; have := T.head.2; omega, hconj⟩

end WeldedNormalForm

end HomotopyWeldedBraidGroup

namespace HomotopyBraidGroup

open _root_.HomotopyBraidGroup

/-! ### 2. Pure Torsion-Freeness and Prime-Order Reduction -/

section TorsionReduction

private def castEquiv {m k : ℕ} (h : m = k) :
    HomotopyBraidGroup m ≃* HomotopyBraidGroup k := by
  subst h
  exact MulEquiv.refl _

private def iterCastSucc (m : ℕ) : (k : ℕ) → HomotopyBraidGroup m →* HomotopyBraidGroup (m + k)
  | 0 => MonoidHom.id _
  | k + 1 => (castSuccHom (m + k)).comp (iterCastSucc m k)

private lemma iterCastSucc_injective (m : ℕ) :
    ∀ k : ℕ, Function.Injective (iterCastSucc m k)
  | 0 => Function.injective_id
  | k + 1 => (castSuccHom_injective (m + k)).comp (iterCastSucc_injective m k)

private def embedLeHom {m n : ℕ} (h : m ≤ n) :
    HomotopyBraidGroup m →* HomotopyBraidGroup n :=
  (castEquiv (Nat.add_sub_of_le h)).toMonoidHom.comp (iterCastSucc m (n - m))

private lemma embedLeHom_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (embedLeHom h) :=
  (castEquiv (Nat.add_sub_of_le h)).injective.comp (iterCastSucc_injective m (n - m))

/-- The pure homotopy braid group `pureSubgroup n` is torsion-free for every `n`. -/
theorem pureHomotopyBraid_isMulTorsionFree (n : ℕ) : IsMulTorsionFree (pureSubgroup n) :=
  isMulTorsionFree_pureSubgroup n

private lemma permHom_ne_one_of_orderOf_prime {n p : ℕ} {β : HomotopyBraidGroup n}
    (hp : p.Prime) (hord : orderOf β = p) : permHom n β ≠ 1 := by
  intro hperm
  have hβp : β ^ p = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hfin : IsOfFinOrder (⟨β, mem_pureSubgroup_iff.mpr hperm⟩ : pureSubgroup n) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, Subtype.ext hβp⟩
  have := pureHomotopyBraid_isMulTorsionFree n
  have h1 : (⟨β, mem_pureSubgroup_iff.mpr hperm⟩ : pureSubgroup n) = 1 := hfin.eq_one'
  have hβ1 : β = 1 := congrArg Subtype.val h1
  rw [hβ1, orderOf_one] at hord
  exact hp.ne_one hord.symm

/-- Prime-order reduction: if `HomotopyBraidGroup n` is not torsion-free, then there exists a
prime `p ≤ n` and an element `β : HomotopyBraidGroup p` of exact order `p`. -/
theorem exists_prime_orderOf_eq_of_not_isMulTorsionFree {n : ℕ}
    (h : ¬ IsMulTorsionFree (HomotopyBraidGroup n)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ ∃ β : HomotopyBraidGroup p, orderOf β = p := by
  have hex : ∃ γ : HomotopyBraidGroup n, γ ≠ 1 ∧ IsOfFinOrder γ := by
    by_contra! hnot
    exact h (IsMulTorsionFree.of_not_isOfFinOrder hnot)
  obtain ⟨γ, hγne, hγfin⟩ := hex
  have hord_pos : 0 < orderOf γ := hγfin.orderOf_pos
  have hord_ne : orderOf γ ≠ 1 := fun h1 ↦ hγne (orderOf_eq_one_iff.mp h1)
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hord_ne
  have : Fact p.Prime := ⟨hp⟩
  set β : HomotopyBraidGroup n := γ ^ (orderOf γ / p)
  have hβ_pow : β ^ p = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd, pow_orderOf_eq_one]
  have hβ_ne : β ≠ 1 := by
    intro h1
    have hdvd' := orderOf_dvd_of_pow_eq_one h1
    have hlt : orderOf γ / p < orderOf γ := Nat.div_lt_self hord_pos hp.one_lt
    have hq_pos : 0 < orderOf γ / p := Nat.div_pos (Nat.le_of_dvd hord_pos hdvd) hp.pos
    exact Nat.not_dvd_of_pos_of_lt hq_pos hlt hdvd'
  have hβord : orderOf β = p := orderOf_eq_prime hβ_pow hβ_ne
  have hperm_ne : permHom n β ≠ 1 := permHom_ne_one_of_orderOf_prime hp hβord
  have hmoved : ∃ x : Fin n, permHom n β x ≠ x := by
    by_contra! hfix
    exact hperm_ne (Equiv.Perm.ext hfix)
  obtain ⟨x, hx⟩ := hmoved
  set c : Equiv.Perm (Fin n) := (permHom n β).cycleOf x
  set S : Finset (Fin n) := c.support
  have hc_cyc : c.IsCycle := Equiv.Perm.isCycle_cycleOf _ hx
  have hperm_pow : permHom n β ^ p = 1 := by
    rw [← map_pow, hβ_pow, map_one]
  have hSdvd : S.card ∣ p := by
    rw [← hc_cyc.orderOf]
    exact (Equiv.Perm.orderOf_cycleOf_dvd_orderOf _ x).trans (orderOf_dvd_of_pow_eq_one hperm_pow)
  have hS2 : 2 ≤ S.card := hc_cyc.two_le_card_support
  have hSp : S.card = p := (hp.eq_one_or_self_of_dvd S.card hSdvd).resolve_left (by omega)
  have hpn : p ≤ n :=
    calc p = S.card := hSp.symm
      _ ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hstab : β ∈ strandStab S := by
    rw [mem_strandStab_iff]
    intro i
    simp only [S, Equiv.Perm.mem_support]
    constructor
    · intro hci
      have hsame : (permHom n β).SameCycle x i := by
        by_contra hns
        exact hci (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns)
      have hci' : permHom n β i ≠ i := by
        rwa [← hsame.cycleOf_apply]
      have hsame' : (permHom n β).SameCycle x (permHom n β i) :=
        Equiv.Perm.sameCycle_apply_right.mpr hsame
      rw [hsame'.cycleOf_apply]
      exact (permHom n β).injective.ne hci'
    · intro hcf
      have hsame' : (permHom n β).SameCycle x (permHom n β i) := by
        by_contra hns
        exact hcf (Equiv.Perm.cycleOf_apply_of_not_sameCycle hns)
      have hsame : (permHom n β).SameCycle x i :=
        Equiv.Perm.sameCycle_apply_right.mp hsame'
      rw [hsame.cycleOf_apply]
      rw [hsame'.cycleOf_apply] at hcf
      intro hfi
      exact hcf (congrArg (permHom n β) hfi)
  set βS : HomotopyBraidGroup S.card := forgetStrand S ⟨β, hstab⟩
  have hxS : x ∈ S := by
    rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
    exact hx
  have hβS_pow : βS ^ p = 1 := by
    rw [← map_pow, show (⟨β, hstab⟩ : strandStab S) ^ p = 1 from Subtype.ext hβ_pow, map_one]
  have hβS_ne : βS ≠ 1 := by
    intro h1
    let k : Fin S.card := (S.orderIsoOfFin rfl).symm ⟨x, hxS⟩
    have hk_eq : S.orderEmbOfFin rfl k = x := by
      rw [← Finset.coe_orderIsoOfFin_apply S rfl k]
      exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hxS⟩)
    have hpermS := permHom_forgetStrand S ⟨β, hstab⟩ k
    change _ = permHom n β _ at hpermS
    rw [show forgetStrand S ⟨β, hstab⟩ = 1 from h1, map_one, Equiv.Perm.one_apply, hk_eq]
      at hpermS
    exact hx hpermS.symm
  refine ⟨p, hp, hpn, castEquiv hSp βS, orderOf_eq_prime ?_ ?_⟩
  · rw [← map_pow, hβS_pow, map_one]
  · intro h1
    exact hβS_ne ((castEquiv hSp).injective (h1.trans (map_one _).symm))

end TorsionReduction

/-! ### 3. Conjugacy Characterization of Torsion -/

section Characterization

/-- Characterization of torsion in `HomotopyBraidGroup n`: `HomotopyBraidGroup n` fails to be
torsion-free if and only if for some prime `p ≤ n`, `HomotopyWeldedBraidGroup.lambda p` is
conjugate in `HomotopyWeldedBraidGroup p` to a classical homotopy braid `ofHomotopyBraid p b`. -/
theorem not_isMulTorsionFree_iff_exists_prime_isConj_lambda (n : ℕ) :
    ¬ IsMulTorsionFree (HomotopyBraidGroup n) ↔
      ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ ∃ b : HomotopyBraidGroup p,
        IsConj (HomotopyWeldedBraidGroup.lambda p)
          (HomotopyWeldedBraidGroup.ofHomotopyBraid p b) := by
  constructor
  · intro h
    obtain ⟨p, hp, hpn, b, hbord⟩ := exists_prime_orderOf_eq_of_not_isMulTorsionFree h
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, hpn, b, ?_⟩
    have hperm_ne : permHom p b ≠ 1 := permHom_ne_one_of_orderOf_prime hp hbord
    have hb_pow : b ^ p = 1 :=
      calc b ^ p = b ^ orderOf b := congrArg (b ^ ·) hbord.symm
        _ = 1 := pow_orderOf_eq_one b
    have hperm_pow : permHom p b ^ p = 1 := by
      rw [← map_pow, hb_pow, map_one]
    have hperm_ord : orderOf (permHom p b) = p := orderOf_eq_prime hperm_pow hperm_ne
    have hcyc : (permHom p b).IsCycle :=
      Equiv.Perm.isCycle_of_prime_order'' (by simpa using hp) (by simpa using hperm_ord)
    have hcard : (permHom p b).support.card = p := by
      rw [← hcyc.orderOf, hperm_ord]
    set β : HomotopyWeldedBraidGroup p := HomotopyWeldedBraidGroup.ofHomotopyBraid p b
    set lam : HomotopyWeldedBraidGroup p := HomotopyWeldedBraidGroup.lambda p
    have hβ_cyc : (HomotopyWeldedBraidGroup.permHom p β).IsCycle := by
      simpa [β, HomotopyWeldedBraidGroup.permHom_ofHomotopyBraid] using hcyc
    have hβ_card : (HomotopyWeldedBraidGroup.permHom p β).support.card = p := by
      simpa [β, HomotopyWeldedBraidGroup.permHom_ofHomotopyBraid] using hcard
    obtain ⟨F, hF, hconj⟩ :=
      HomotopyWeldedBraidGroup.isConj_wTreeProd_mul_lambda_of_isNCycle hβ_cyc hβ_card
    set u : HomotopyWeldedBraidGroup p := HomotopyWeldedBraidGroup.WTree.surgeryProd F
    have hβ_pow : β ^ p = 1 := by
      rw [← map_pow, hb_pow, map_one]
    have hulam_pow : (u * lam) ^ p = 1 := by
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj
      rw [← hc, conj_pow, hβ_pow, mul_one, mul_inv_cancel]
    have hpow_expand : ∀ m : ℕ,
        (u * lam) ^ m =
          ((List.range m).map (fun k ↦ lam ^ k * u * (lam ^ k)⁻¹)).prod * lam ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, List.range_succ, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, pow_succ]
        group
    have hrange_prod : ((List.range p).map (fun k ↦ lam ^ k * u * (lam ^ k)⁻¹)).prod = 1 := by
      have hp1 := hpow_expand p
      rw [hulam_pow, HomotopyWeldedBraidGroup.lambda_pow_self, mul_one] at hp1
      exact hp1.symm
    have hconj_pow : ∀ k : ℕ,
        ∃ Fk : List (HomotopyWeldedBraidGroup.WTree p),
          (∀ T ∈ Fk, T.head = (TauCeti.BraidGroup.cyclicShiftPerm p ^ k)
            ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩) ∧
          lam ^ k * u * (lam ^ k)⁻¹ = HomotopyWeldedBraidGroup.WTree.surgeryProd Fk := by
      intro k
      induction k with
      | zero =>
        exact ⟨F, fun T hT ↦ Fin.ext (hF T hT), by simp [u]⟩
      | succ k ih =>
        obtain ⟨Fk, hFk, hFk_eq⟩ := ih
        obtain ⟨Fk', hFk', hconj'⟩ := HomotopyWeldedBraidGroup.lambda_conj_wTreeProd Fk hFk
        refine ⟨Fk', fun T hT ↦ ?_, ?_⟩
        · rw [hFk' T hT, pow_succ', Equiv.Perm.mul_apply]
        · calc lam ^ (k + 1) * u * (lam ^ (k + 1))⁻¹
              = lam * (lam ^ k * u * (lam ^ k)⁻¹) * lam⁻¹ := by
                rw [pow_succ']
                group
            _ = lam * HomotopyWeldedBraidGroup.WTree.surgeryProd Fk * lam⁻¹ := by
                rw [hFk_eq]
            _ = HomotopyWeldedBraidGroup.WTree.surgeryProd Fk' := hconj'
    let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
    have hshift_fix : ∀ j ∈ List.range (p - 1),
        HomotopyWeldedBraidGroup.artinRep p (lam ^ (j + 1) * u * (lam ^ (j + 1))⁻¹)
          (ReducedFreeGroup.of lastIdx) = ReducedFreeGroup.of lastIdx := by
      intro j hj
      rw [List.mem_range] at hj
      obtain ⟨Fk, hFk, hFk_eq⟩ := hconj_pow (j + 1)
      rw [hFk_eq]
      apply HomotopyWeldedBraidGroup.WTree.artinRep_surgeryProd_of_forall_ne_head
      intro T hT hEq
      rw [hFk T hT] at hEq
      have hval := congrArg Fin.val hEq
      rw [HomotopyWeldedBraidGroup.val_cyclicShiftPerm_pow] at hval
      have hmod : (lastIdx.1 + (j + 1)) % p = j := by
        have heq : lastIdx.1 + (j + 1) = p + j := by
          change p - 1 + (j + 1) = p + j
          omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval
      change p - 1 = j at hval
      omega
    have htail_fix : ∀ l : List ℕ, (∀ j ∈ l, j ∈ List.range (p - 1)) →
        HomotopyWeldedBraidGroup.artinRep p
          ((l.map (fun j ↦ lam ^ (j + 1) * u * (lam ^ (j + 1))⁻¹)).prod)
          (ReducedFreeGroup.of lastIdx) = ReducedFreeGroup.of lastIdx := by
      intro l hl
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, MulAut.mul_apply,
          ih (fun m hm ↦ hl m (List.mem_cons_of_mem j hm)),
          hshift_fix j (hl j List.mem_cons_self)]
    have hsplit_prod :
        u * ((List.range (p - 1)).map
          (fun j ↦ lam ^ (j + 1) * u * (lam ^ (j + 1))⁻¹)).prod = 1 := by
      have hrange := hrange_prod
      rw [show List.range p = List.range ((p - 1) + 1) from
          congrArg List.range (Nat.sub_add_cancel hp.pos).symm,
        List.range_succ_eq_map, List.map_cons, List.prod_cons, pow_zero, one_mul, inv_one,
        mul_one, List.map_map] at hrange
      exact hrange
    have hu_fix_last :
        HomotopyWeldedBraidGroup.artinRep p u (ReducedFreeGroup.of lastIdx) =
          ReducedFreeGroup.of lastIdx := by
      have h1 := congrArg (fun g : HomotopyWeldedBraidGroup p ↦
        HomotopyWeldedBraidGroup.artinRep p g (ReducedFreeGroup.of lastIdx)) hsplit_prod
      rwa [map_mul, MulAut.mul_apply, map_one, MulAut.one_apply,
        htail_fix (List.range (p - 1)) (fun _ h ↦ h)] at h1
    have hu_eq_one : u = 1 := by
      apply HomotopyWeldedBraidGroup.artinRep_injective p
      apply MulEquiv.toMonoidHom_injective
      apply ReducedFreeGroup.hom_ext
      intro i
      change HomotopyWeldedBraidGroup.artinRep p u (ReducedFreeGroup.of i) =
        HomotopyWeldedBraidGroup.artinRep p 1 (ReducedFreeGroup.of i)
      rw [map_one, MulAut.one_apply]
      by_cases hi : i = lastIdx
      · rw [hi, hu_fix_last]
      · refine HomotopyWeldedBraidGroup.WTree.artinRep_surgeryProd_of_forall_ne_head
          fun T hT hEq ↦ ?_
        apply hi
        ext
        rw [hEq, hF T hT]
    rw [hu_eq_one, one_mul] at hconj
    exact hconj.symm
  · rintro ⟨p, hp, hpn, b, hconj⟩
    obtain ⟨c, hc⟩ := isConj_iff.mp hconj
    have hord_of : orderOf (HomotopyWeldedBraidGroup.ofHomotopyBraid p b) =
        orderOf (HomotopyWeldedBraidGroup.lambda p) := by
      rw [← hc, show c * HomotopyWeldedBraidGroup.lambda p * c⁻¹ =
          (MulAut.conj c).toMonoidHom (HomotopyWeldedBraidGroup.lambda p) from rfl,
        orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective]
    rw [HomotopyWeldedBraidGroup.orderOf_lambda hp.one_le,
      orderOf_injective (HomotopyWeldedBraidGroup.ofHomotopyBraid p)
        (HomotopyWeldedBraidGroup.ofHomotopyBraid_injective p)] at hord_of
    have hord_emb : orderOf (embedLeHom hpn b) = p := by
      rw [orderOf_injective (embedLeHom hpn) (embedLeHom_injective hpn), hord_of]
    have hfin : IsOfFinOrder (embedLeHom hpn b) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos,
        calc (embedLeHom hpn b) ^ p
            = (embedLeHom hpn b) ^ orderOf (embedLeHom hpn b) := congrArg (_ ^ ·) hord_emb.symm
          _ = 1 := pow_orderOf_eq_one (embedLeHom hpn b)⟩
    intro htf
    have h1 : embedLeHom hpn b = 1 := hfin.eq_one'
    rw [h1, orderOf_one] at hord_emb
    exact hp.ne_one hord_emb.symm

end Characterization

end HomotopyBraidGroup

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

namespace HomotopyWeldedBraidGroup

open _root_.HomotopyWeldedBraidGroup

section Witnesses

/-- Non-vacuity witness on `3` strands: the classical $3$-cycle braid `sigma 0 * sigma 1` in
`HomotopyWeldedBraidGroup 3` satisfies the $n$-cycle hypothesis of
`isConj_wTreeProd_mul_lambda_of_isNCycle`, yielding a conjugate `WTree.surgeryProd F * lambda 3`
with all heads on strand `2`. -/
theorem isConj_wTreeProd_mul_lambda_sigma_three :
    ∃ F : List (WTree 3),
      (∀ T ∈ F, T.head.1 = 2) ∧
      IsConj (sigma (0 : Fin (3 - 1)) * sigma (1 : Fin (3 - 1)))
        (WTree.surgeryProd F * lambda 3) := by
  have hperm :
      permHom 3 (sigma (0 : Fin (3 - 1)) * sigma (1 : Fin (3 - 1))) =
        TauCeti.BraidGroup.cyclicShiftPerm 3 := by
    ext k
    rw [map_mul, permHom_sigma, permHom_sigma, Equiv.Perm.mul_apply,
      TauCeti.BraidGroup.val_cyclicShiftPerm_apply,
      TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_transposition_apply]
    fin_cases k <;> decide
  have hcyc :
      (permHom 3 (sigma (0 : Fin (3 - 1)) * sigma (1 : Fin (3 - 1)))).IsCycle := by
    rw [hperm, ← finRotate_eq_cyclicShiftPerm 3]
    exact isCycle_finRotate_of_le (by decide)
  have hcard :
      (permHom 3 (sigma (0 : Fin (3 - 1)) * sigma (1 : Fin (3 - 1)))).support.card = 3 := by
    rw [hperm, ← finRotate_eq_cyclicShiftPerm 3, support_finRotate_of_le (by decide),
      Finset.card_univ, Fintype.card_fin]
  simpa using isConj_wTreeProd_mul_lambda_of_isNCycle hcyc hcard

end Witnesses

end HomotopyWeldedBraidGroup

end Papers.arxiv_2405_04422
