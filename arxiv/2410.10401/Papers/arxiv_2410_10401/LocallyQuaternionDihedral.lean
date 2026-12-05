module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Surbhi and Geetha Venkataraman,
"Infinite groups with isomorphic power graph and commuting graph", arXiv:2410.10401 (v1),
https://arxiv.org/abs/2410.10401v1. Original paper copyright (c) 2024 Surbhi and Geetha
Venkataraman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Papers.arxiv_2410_10401.Groups
public import Papers.arxiv_2410_10401.HierarchyEquality

/-!
# Power and Commuting Graphs of Locally Quaternion and Dihedral Groups (`arXiv:2410.10401v1`)

Lean 4 formalization of the first half of Section 3 (Corollary 4, Theorem 4, and the structural
graph-join decomposition) of Surbhi and Geetha Venkataraman, *Infinite groups with isomorphic power
graph and commuting graph* (`arXiv:2410.10401v1`), analyzing the graph hierarchy on the generalized
quaternion groups $Q_{2^{n+1}}$, the $2$-power dihedral groups $D_{2 \cdot 2^n}$, the locally
quaternion group $Q_{2^\infty}$ (`LocallyQuaternionGroup`), and the locally dihedral group
$D_{2^\infty}$ (`LocallyDihedralGroup`):

1. **Finite $2$-power generalized quaternion and dihedral groups**: establishes
   `powerGraph = enhancedPowerGraph = totalCommutingGraph` on `QuaternionGroup (2 ^ n)` for all
   `n : ℕ`, `powerGraph = enhancedPowerGraph` on `DihedralGroup (2 ^ n)` for all `n : ℕ`, and
   strict inclusion `enhancedPowerGraph < totalCommutingGraph` on `DihedralGroup (2 ^ (n + 1))`.
2. **Hierarchy equalities and strict inclusions on $Q_{2^\infty}$ and $D_{2^\infty}$
   (Corollary 4)**:
   deduces via the ascending chains `locallyQuaternionChain` and `locallyDihedralChain` and the
   hereditary criterion `Papers.arxiv_2410_10401.hereditary_chain_iff` that
   `powerGraph LocallyQuaternionGroup = enhancedPowerGraph LocallyQuaternionGroup =
   totalCommutingGraph LocallyQuaternionGroup`, whereas
   `enhancedPowerGraph LocallyDihedralGroup = powerGraph LocallyDihedralGroup <
   totalCommutingGraph LocallyDihedralGroup`.
3. **Graph isomorphism $\mathrm{Pow}(Q_{2^\infty}) \cong \mathrm{Com}(D_{2^\infty})$ (Theorem 4),
   structural join decomposition, and Cameron's first infinite-group question**: constructs the
   explicit coset bijection `locallyQuaternionEquivLocallyDihedral` ($c \mapsto c$, $c x \mapsto
   c s$), upgrades it to explicit graph isomorphisms
   `locallyQuaternionCommIsoLocallyDihedralComm` and
   `locallyQuaternionPowerIsoLocallyDihedralComm`, proves the structural graph-join decomposition
   $(K_\infty \sqcup \infty K_2) \nabla K_2$ for both $\mathrm{Com}(D_{2^\infty})$ and
   $\mathrm{Pow}(Q_{2^\infty})$, and packages the infinite answer to Cameron's first question
   (`exists_infinite_nonisomorphic_powerGraph_iso_totalCommutingGraph`).

## Main declarations

- `QuaternionGroup.powerGraph_two_pow_eq_enhancedPowerGraph`,
  `QuaternionGroup.enhancedPowerGraph_two_pow_eq_totalCommutingGraph`,
  `QuaternionGroup.powerGraph_two_pow_eq_totalCommutingGraph`.
- `DihedralGroup.powerGraph_two_pow_eq_enhancedPowerGraph`,
  `DihedralGroup.enhancedPowerGraph_two_pow_lt_totalCommutingGraph`.
- `locallyQuaternion_powerGraph_eq_enhancedPowerGraph`,
  `locallyQuaternion_enhancedPowerGraph_eq_totalCommutingGraph`,
  `locallyQuaternion_powerGraph_eq_totalCommutingGraph`.
- `locallyDihedral_enhancedPowerGraph_eq_powerGraph`,
  `locallyDihedral_enhancedPowerGraph_lt_totalCommutingGraph`,
  `locallyDihedral_enhancedPowerGraph_ne_totalCommutingGraph`,
  `locallyDihedral_powerGraph_ne_totalCommutingGraph`.
- `locallyQuaternionEquivLocallyDihedral`,
  `locallyQuaternionCommIsoLocallyDihedralComm`,
  `locallyQuaternionPowerIsoLocallyDihedralComm`,
  `nonempty_locallyQuaternion_powerGraph_iso_locallyDihedral_totalCommutingGraph`,
  `nonempty_locallyDihedral_totalCommutingGraph_iso_join`,
  `nonempty_locallyQuaternion_powerGraph_iso_join`,
  `exists_infinite_nonisomorphic_powerGraph_iso_totalCommutingGraph`.

## Source correspondence

Source correspondence in `arXiv:2410.10401v1`
(`infinite_groups_with_isomorphic-power_and_commuting_graphs_arxiv.tex` under
`arXiv:2410.10401`):
- Section 3, finite-chain remarks (lines 274–280):
  `QuaternionGroup.powerGraph_two_pow_eq_enhancedPowerGraph`,
  `QuaternionGroup.enhancedPowerGraph_two_pow_eq_totalCommutingGraph`,
  `QuaternionGroup.powerGraph_two_pow_eq_totalCommutingGraph`,
  `DihedralGroup.powerGraph_two_pow_eq_enhancedPowerGraph`,
  `DihedralGroup.enhancedPowerGraph_two_pow_lt_totalCommutingGraph`.
- `\label{Cor_1}` (Corollary 4, lines 282–287):
  `locallyQuaternion_powerGraph_eq_enhancedPowerGraph`,
  `locallyQuaternion_enhancedPowerGraph_eq_totalCommutingGraph`,
  `locallyQuaternion_powerGraph_eq_totalCommutingGraph`,
  `locallyDihedral_enhancedPowerGraph_eq_powerGraph`,
  `locallyDihedral_enhancedPowerGraph_lt_totalCommutingGraph`,
  `locallyDihedral_enhancedPowerGraph_ne_totalCommutingGraph`,
  `locallyDihedral_powerGraph_ne_totalCommutingGraph`.
- `\label{thm4}`, `\label{theo4}` (Theorem 4 and structural join decomposition, lines 197–202,
  291–306, 377):
  `locallyQuaternionEquivLocallyDihedral`,
  `locallyQuaternionCommIsoLocallyDihedralComm`,
  `locallyQuaternionPowerIsoLocallyDihedralComm`,
  `nonempty_locallyQuaternion_powerGraph_iso_locallyDihedral_totalCommutingGraph`,
  `nonempty_locallyDihedral_totalCommutingGraph_iso_join`,
  `nonempty_locallyQuaternion_powerGraph_iso_join`,
  `exists_infinite_nonisomorphic_powerGraph_iso_totalCommutingGraph`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10401

open scoped GeneralizedDicyclic Papers.arxiv_2410_10401

/-! ### 1. Finite $2$-Power Generalized Quaternion and Dihedral Groups -/

section FiniteTwoPowerGroups

private lemma powerGraph_eq_enhancedPowerGraph_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : Group.powerGraph G₁ = Group.enhancedPowerGraph G₁) :
    Group.powerGraph G₂ = Group.enhancedPowerGraph G₂ := by
  ext u v
  have h1 := e.symm.powerGraphIso.map_rel_iff (a := u) (b := v)
  have h2 := e.symm.enhancedPowerGraphIso.map_rel_iff (a := u) (b := v)
  simp only [MulEquiv.powerGraphIso_apply, MulEquiv.enhancedPowerGraphIso_apply, h] at h1 h2
  exact h1.symm.trans h2

private lemma enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (h : Group.enhancedPowerGraph G₁ = Group.totalCommutingGraph G₁) :
    Group.enhancedPowerGraph G₂ = Group.totalCommutingGraph G₂ := by
  ext u v
  have h1 := e.symm.enhancedPowerGraphIso.map_rel_iff (a := u) (b := v)
  have h2 := e.symm.totalCommutingGraphIso.map_rel_iff (a := u) (b := v)
  simp only [MulEquiv.enhancedPowerGraphIso_apply,
    MulEquiv.totalCommutingGraphIso_apply, h] at h1 h2
  exact h1.symm.trans h2

private lemma natCard_multiplicative_zmod (n : ℕ) [NeZero n] :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

private lemma prime_eq_two_of_dvd_two_pow {p m : ℕ} (hp : p.Prime) (hdvd : p ∣ 2 ^ m) : p = 2 :=
  ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm

private lemma powerGraph_eq_enhancedPowerGraph_of_card_two_pow {G : Type*} [Group G] {m : ℕ}
    (hcard : Nat.card G = 2 ^ m) :
    Group.powerGraph G = Group.enhancedPowerGraph G := by
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have htors : IsMulTorsion G := fun g ↦ isOfFinOrder_of_finite g
  rw [powerGraph_eq_enhancedPowerGraph_iff_of_isTorsion htors]
  rintro ⟨p, q, H, hp, hq, hpq, ⟨e⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hcardH : Nat.card H = p * q := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, natCard_multiplicative_zmod p,
      natCard_multiplicative_zmod q]
  have hdvd : p * q ∣ 2 ^ m := by
    rw [← hcardH, ← hcard]
    exact Subgroup.card_subgroup_dvd_card H
  have hp2 : p = 2 := prime_eq_two_of_dvd_two_pow hp ((dvd_mul_right p q).trans hdvd)
  have hq2 : q = 2 := prime_eq_two_of_dvd_two_pow hq ((dvd_mul_left q p).trans hdvd)
  exact hpq (hp2.trans hq2.symm)

private lemma natCard_quaternionGroup_two_pow (n : ℕ) :
    Nat.card (QuaternionGroup (2 ^ n)) = 2 ^ (n + 2) := by
  have : NeZero (2 * 2 ^ n) := ⟨by positivity⟩
  rw [← Nat.card_congr (GeneralizedDicyclic.mulEquivQuaternionGroup (2 ^ n)).toEquiv,
    GeneralizedDicyclic.natCard_eq_two_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  ring

private lemma existsUnique_orderOf_eq_two_quaternionGroup_two_pow (n : ℕ) :
    ∃! g : QuaternionGroup (2 ^ n), orderOf g = 2 := by
  let N := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by decide) n
  have : NeZero (2 * N) := ⟨by positivity⟩
  let z : Multiplicative (ZMod (2 * N)) := Multiplicative.ofAdd (N : ZMod (2 * N))
  have hz_ord : orderOf z = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime (Fact.out : z ^ 2 = 1) fun h1 ↦ ?_
    have hcast : ((N : ℕ) : ZMod (2 * N)) = 0 := Multiplicative.ofAdd.injective h1
    have hdvd : 2 * N ∣ N := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    exact Nat.not_dvd_of_pos_of_lt hN_pos (by omega) hdvd
  have hinv : ∀ a : Multiplicative (ZMod (2 * N)), a ^ 2 = 1 → a = 1 ∨ a = z := by
    intro a ha
    have hcast : (((2 * a.toAdd.val : ℕ) : ZMod (2 * N))) = 0 := by
      have h2 : (2 : ℕ) • a.toAdd = 0 := by simpa [toAdd_pow] using congrArg Multiplicative.toAdd ha
      rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val a.toAdd] at h2
      exact_mod_cast h2
    have hdvd : 2 * N ∣ 2 * a.toAdd.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hdvdN : N ∣ a.toAdd.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
    obtain ⟨k, hk⟩ := hdvdN
    have hlt : a.toAdd.val < 2 * N := ZMod.val_lt a.toAdd
    have hk_lt : k < 2 := by
      by_contra hk2
      have hge : 2 * N ≤ N * k := by
        calc 2 * N = N * 2 := mul_comm 2 N
          _ ≤ N * k := Nat.mul_le_mul_left N (by omega)
      omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left
      apply Multiplicative.toAdd.injective
      exact ZMod.val_injective (2 * N) (by simpa using hk)
    · right
      apply Multiplicative.toAdd.injective
      have hz_val : (N : ZMod (2 * N)).val = N := ZMod.val_natCast_of_lt (by omega)
      exact ZMod.val_injective (2 * N) (by simpa [z, hz_val] using hk)
  obtain ⟨g₀, hg₀, huniq⟩ := GeneralizedDicyclic.existsUnique_orderOf_eq_two hz_ord hinv
  let e := GeneralizedDicyclic.mulEquivQuaternionGroup N
  refine ⟨e g₀, (MulEquiv.orderOf_eq e g₀).trans hg₀, fun g hg ↦ ?_⟩
  have hsymm : e.symm g = g₀ := huniq (e.symm g) ((MulEquiv.orderOf_eq e.symm g).trans hg)
  exact e.symm_apply_eq.mp hsymm

/-- For every `n : ℕ`, the power graph and enhanced power graph of `QuaternionGroup (2 ^ n)`
coincide. -/
theorem QuaternionGroup.powerGraph_two_pow_eq_enhancedPowerGraph (n : ℕ) :
    Group.powerGraph (QuaternionGroup (2 ^ n)) =
      Group.enhancedPowerGraph (QuaternionGroup (2 ^ n)) :=
  powerGraph_eq_enhancedPowerGraph_of_card_two_pow (natCard_quaternionGroup_two_pow n)

private lemma kleinFour_fst_ne_snd :
    ((Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2)))) ≠
      (1, Multiplicative.ofAdd 1) := by
  decide

private lemma orderOf_kleinFour_fst :
    orderOf ((Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2)))) = 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  orderOf_eq_prime (by decide) (by decide)

private lemma orderOf_kleinFour_snd :
    orderOf (((1 : Multiplicative (ZMod 2)), Multiplicative.ofAdd (1 : ZMod 2))) = 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  orderOf_eq_prime (by decide) (by decide)

/-- For every `n : ℕ`, the enhanced power graph and commuting graph of `QuaternionGroup (2 ^ n)`
coincide. -/
theorem QuaternionGroup.enhancedPowerGraph_two_pow_eq_totalCommutingGraph (n : ℕ) :
    Group.enhancedPowerGraph (QuaternionGroup (2 ^ n)) =
      Group.totalCommutingGraph (QuaternionGroup (2 ^ n)) := by
  let Q := QuaternionGroup (2 ^ n)
  have hcard : Nat.card Q = 2 ^ (n + 2) := natCard_quaternionGroup_two_pow n
  have hfin : Finite Q := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  rw [enhancedPowerGraph_eq_totalCommutingGraph_iff Q]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, ⟨e⟩⟩
    have : Infinite H := Infinite.of_injective e.symm e.symm.injective
    exact not_finite H
  · rintro ⟨p, H, hp, ⟨e⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    have : Infinite (Multiplicative ℤ × Multiplicative (ZMod p)) :=
      Infinite.of_injective (fun m ↦ (m, 1)) fun _ _ h ↦ congrArg Prod.fst h
    have : Infinite H := Infinite.of_injective e.symm e.symm.injective
    exact not_finite H
  · rintro ⟨p, H, hp, ⟨e⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    have hcardH : Nat.card H = p * p := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod, natCard_multiplicative_zmod p]
    have hdvd : p * p ∣ 2 ^ (n + 2) := by
      rw [← hcardH, ← hcard]
      exact Subgroup.card_subgroup_dvd_card H
    have hp2 : p = 2 := prime_eq_two_of_dvd_two_pow hp ((dvd_mul_right p p).trans hdvd)
    subst hp2
    let u₁ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
    let u₂ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
    let g₁ : Q := (e.symm u₁ : H)
    let g₂ : Q := (e.symm u₂ : H)
    have hg₁_ord : orderOf g₁ = 2 := by
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, orderOf_kleinFour_fst]
    have hg₂_ord : orderOf g₂ = 2 := by
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, orderOf_kleinFour_snd]
    obtain ⟨g₀, -, huniq⟩ := existsUnique_orderOf_eq_two_quaternionGroup_two_pow n
    have hg_eq : g₁ = g₂ := (huniq g₁ hg₁_ord).trans (huniq g₂ hg₂_ord).symm
    exact kleinFour_fst_ne_snd (e.symm.injective (Subtype.ext hg_eq))

/-- For every `n : ℕ`, the power graph and commuting graph of `QuaternionGroup (2 ^ n)`
coincide. -/
theorem QuaternionGroup.powerGraph_two_pow_eq_totalCommutingGraph (n : ℕ) :
    Group.powerGraph (QuaternionGroup (2 ^ n)) =
      Group.totalCommutingGraph (QuaternionGroup (2 ^ n)) :=
  (QuaternionGroup.powerGraph_two_pow_eq_enhancedPowerGraph n).trans
    (QuaternionGroup.enhancedPowerGraph_two_pow_eq_totalCommutingGraph n)

/-- For every `n : ℕ`, the power graph and enhanced power graph of `DihedralGroup (2 ^ n)`
coincide. -/
theorem DihedralGroup.powerGraph_two_pow_eq_enhancedPowerGraph (n : ℕ) :
    Group.powerGraph (DihedralGroup (2 ^ n)) =
      Group.enhancedPowerGraph (DihedralGroup (2 ^ n)) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hcard : Nat.card (DihedralGroup (2 ^ n)) = 2 ^ (n + 1) := by
    rw [← Nat.card_congr (GeneralizedDihedral.mulEquivDihedralGroup (2 ^ n)).toEquiv,
      GeneralizedDihedral.natCard_eq_two_mul, Nat.card_eq_fintype_card,
      Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    ring
  exact powerGraph_eq_enhancedPowerGraph_of_card_two_pow hcard

/-- For every `n : ℕ`, the enhanced power graph of `DihedralGroup (2 ^ (n + 1))` is strictly
contained in its commuting graph. -/
theorem DihedralGroup.enhancedPowerGraph_two_pow_lt_totalCommutingGraph (n : ℕ) :
    Group.enhancedPowerGraph (DihedralGroup (2 ^ (n + 1))) <
      Group.totalCommutingGraph (DihedralGroup (2 ^ (n + 1))) := by
  let N := 2 ^ (n + 1)
  have : NeZero N := ⟨by positivity⟩
  refine lt_of_le_of_ne (Group.enhancedPowerGraph_le_totalCommutingGraph _) fun heq ↦ ?_
  let i₀ : ZMod N := (2 ^ n : ℕ)
  have huv : (DihedralGroup.r i₀ : DihedralGroup N) ≠ DihedralGroup.sr 0 := fun h ↦ nomatch h
  have hi₀_add : i₀ + i₀ = 0 := by
    change ((2 ^ n : ℕ) : ZMod N) + ((2 ^ n : ℕ) : ZMod N) = 0
    rw [← Nat.cast_add, show 2 ^ n + 2 ^ n = N by dsimp [N]; ring, ZMod.natCast_self]
  have hi₀_neg : -i₀ = i₀ := neg_eq_iff_add_eq_zero.mpr hi₀_add
  have hcomm : (Group.totalCommutingGraph (DihedralGroup N)).Adj
      (DihedralGroup.r i₀) (DihedralGroup.sr 0) := by
    rw [Group.totalCommutingGraph_adj]
    refine ⟨huv, ?_⟩
    change DihedralGroup.r i₀ * DihedralGroup.sr 0 = DihedralGroup.sr 0 * DihedralGroup.r i₀
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add, hi₀_neg]
  have henh : (Group.enhancedPowerGraph (DihedralGroup N)).Adj
      (DihedralGroup.r i₀) (DihedralGroup.sr 0) := heq.symm ▸ hcomm
  rw [Group.enhancedPowerGraph_adj] at henh
  obtain ⟨-, z, hu, hv⟩ := henh
  rcases z with j | j
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hv
    rw [DihedralGroup.r_zpow] at hk
    exact nomatch hk
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hsr_sq : (DihedralGroup.sr j) ^ (2 : ℤ) = 1 := by
      rw [zpow_two, DihedralGroup.sr_mul_sr, sub_self, DihedralGroup.r_zero]
    have hdiv : k = 2 * (k / 2) + k % 2 := by omega
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rw [hdiv, zpow_add, zpow_mul, hsr_sq, one_zpow, one_mul] at hk
    rcases hmod with h0 | h1
    · rw [h0, zpow_zero, ← DihedralGroup.r_zero, DihedralGroup.r.injEq] at hk
      have hdvd : N ∣ 2 ^ n := (ZMod.natCast_eq_zero_iff _ _).mp hk.symm
      exact Nat.not_dvd_of_pos_of_lt (pow_pos (by decide) n)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)) hdvd
    · rw [h1, zpow_one] at hk
      exact nomatch hk

end FiniteTwoPowerGroups

/-! ### 2. Corollary 4: Graph Hierarchy on $Q_{2^\infty}$ and $D_{2^\infty}$ -/

section Corollary4

/-- On `LocallyQuaternionGroup` ($Q_{2^\infty}$), the power graph equals the enhanced power
graph. -/
theorem locallyQuaternion_powerGraph_eq_enhancedPowerGraph :
    Group.powerGraph LocallyQuaternionGroup =
      Group.enhancedPowerGraph LocallyQuaternionGroup := by
  refine (Papers.arxiv_2410_10401.hereditary_chain_iff monotone_locallyQuaternionChain
    iUnion_locallyQuaternionChain).1.mpr fun i ↦ ?_
  exact powerGraph_eq_enhancedPowerGraph_of_mulEquiv (locallyQuaternionChainMulEquiv i).symm
    (QuaternionGroup.powerGraph_two_pow_eq_enhancedPowerGraph (i + 1))

/-- On `LocallyQuaternionGroup` ($Q_{2^\infty}$), the enhanced power graph equals the commuting
graph. -/
theorem locallyQuaternion_enhancedPowerGraph_eq_totalCommutingGraph :
    Group.enhancedPowerGraph LocallyQuaternionGroup =
      Group.totalCommutingGraph LocallyQuaternionGroup := by
  refine (Papers.arxiv_2410_10401.hereditary_chain_iff monotone_locallyQuaternionChain
    iUnion_locallyQuaternionChain).2.mpr fun i ↦ ?_
  exact enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv
    (locallyQuaternionChainMulEquiv i).symm
    (QuaternionGroup.enhancedPowerGraph_two_pow_eq_totalCommutingGraph (i + 1))

/-- On `LocallyQuaternionGroup` ($Q_{2^\infty}$), the power graph equals the commuting graph. -/
theorem locallyQuaternion_powerGraph_eq_totalCommutingGraph :
    Group.powerGraph LocallyQuaternionGroup =
      Group.totalCommutingGraph LocallyQuaternionGroup :=
  locallyQuaternion_powerGraph_eq_enhancedPowerGraph.trans
    locallyQuaternion_enhancedPowerGraph_eq_totalCommutingGraph

/-- On `LocallyDihedralGroup` ($D_{2^\infty}$), the enhanced power graph equals the power graph. -/
theorem locallyDihedral_enhancedPowerGraph_eq_powerGraph :
    Group.enhancedPowerGraph LocallyDihedralGroup =
      Group.powerGraph LocallyDihedralGroup := by
  symm
  refine (Papers.arxiv_2410_10401.hereditary_chain_iff monotone_locallyDihedralChain
    iUnion_locallyDihedralChain).1.mpr fun i ↦ ?_
  exact powerGraph_eq_enhancedPowerGraph_of_mulEquiv (locallyDihedralChainMulEquiv i).symm
    (DihedralGroup.powerGraph_two_pow_eq_enhancedPowerGraph (i + 2))

/-- On `LocallyDihedralGroup` ($D_{2^\infty}$), the enhanced power graph does not equal the
commuting graph. -/
theorem locallyDihedral_enhancedPowerGraph_ne_totalCommutingGraph :
    Group.enhancedPowerGraph LocallyDihedralGroup ≠
      Group.totalCommutingGraph LocallyDihedralGroup := by
  intro heq
  have h0 : Group.enhancedPowerGraph (locallyDihedralChain 0) =
      Group.totalCommutingGraph (locallyDihedralChain 0) :=
    (Papers.arxiv_2410_10401.hereditary_chain_iff monotone_locallyDihedralChain
      iUnion_locallyDihedralChain).2.mp heq 0
  have hD8 : Group.enhancedPowerGraph (DihedralGroup (2 ^ 2)) =
      Group.totalCommutingGraph (DihedralGroup (2 ^ 2)) :=
    enhancedPowerGraph_eq_totalCommutingGraph_of_mulEquiv (locallyDihedralChainMulEquiv 0) h0
  exact (DihedralGroup.enhancedPowerGraph_two_pow_lt_totalCommutingGraph 1).ne hD8

/-- On `LocallyDihedralGroup` ($D_{2^\infty}$), the enhanced power graph is strictly contained in
the commuting graph. -/
theorem locallyDihedral_enhancedPowerGraph_lt_totalCommutingGraph :
    Group.enhancedPowerGraph LocallyDihedralGroup <
      Group.totalCommutingGraph LocallyDihedralGroup :=
  lt_of_le_of_ne (Group.enhancedPowerGraph_le_totalCommutingGraph _)
    locallyDihedral_enhancedPowerGraph_ne_totalCommutingGraph

/-- On `LocallyDihedralGroup` ($D_{2^\infty}$), the power graph does not equal the commuting
graph. -/
theorem locallyDihedral_powerGraph_ne_totalCommutingGraph :
    Group.powerGraph LocallyDihedralGroup ≠
      Group.totalCommutingGraph LocallyDihedralGroup :=
  locallyDihedral_enhancedPowerGraph_eq_powerGraph ▸
    locallyDihedral_enhancedPowerGraph_ne_totalCommutingGraph

end Corollary4

/-! ### 3. Theorem 4 and Structural Graph-Join Decomposition -/

section Theorem4AndJoin

private lemma generalizedDihedral_commute_rot_rot {A : Type*} [CommGroup A] (a b : A) :
    Commute (GeneralizedDihedral.rot a) (GeneralizedDihedral.rot b) := by
  rw [Commute, SemiconjBy, GeneralizedDihedral.rot_mul_rot, GeneralizedDihedral.rot_mul_rot,
    mul_comm]

private lemma generalizedDihedral_commute_rot_refl_iff {A : Type*} [CommGroup A] {a b : A} :
    Commute (GeneralizedDihedral.rot a) (GeneralizedDihedral.refl b) ↔ a ^ 2 = 1 := by
  rw [Commute, SemiconjBy, GeneralizedDihedral.rot_mul_refl, GeneralizedDihedral.refl_mul_rot,
    GeneralizedDihedral.refl_inj, mul_comm b a⁻¹, mul_left_inj, sq, mul_eq_one_iff_eq_inv]

private lemma generalizedDihedral_commute_refl_rot_iff {A : Type*} [CommGroup A] {a b : A} :
    Commute (GeneralizedDihedral.refl a) (GeneralizedDihedral.rot b) ↔ b ^ 2 = 1 := by
  rw [Commute.symm_iff, generalizedDihedral_commute_rot_refl_iff]

private lemma generalizedDihedral_commute_refl_refl_iff {A : Type*} [CommGroup A] {a b : A} :
    Commute (GeneralizedDihedral.refl a) (GeneralizedDihedral.refl b) ↔ (a * b⁻¹) ^ 2 = 1 := by
  rw [Commute, SemiconjBy, GeneralizedDihedral.refl_mul_refl, GeneralizedDihedral.refl_mul_refl,
    GeneralizedDihedral.rot_inj, sq, mul_eq_one_iff_eq_inv, mul_inv_rev, inv_inv, mul_comm b a⁻¹]

/-- Explicit coset bijection between `LocallyQuaternionGroup` ($Q_{2^\infty}$) and
`LocallyDihedralGroup` ($D_{2^\infty}$) sending `GeneralizedDicyclic.rot c ↦
GeneralizedDihedral.rot c` and `GeneralizedDicyclic.xa c ↦ GeneralizedDihedral.refl c`. -/
def locallyQuaternionEquivLocallyDihedral :
    LocallyQuaternionGroup ≃ LocallyDihedralGroup where
  toFun
    | GeneralizedDicyclic.rot c => GeneralizedDihedral.rot c
    | GeneralizedDicyclic.xa c => GeneralizedDihedral.refl c
  invFun g :=
    if g.right = 1 then GeneralizedDicyclic.rot g.left
    else GeneralizedDicyclic.xa g.left
  left_inv := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rintro (c | c)
    · simp
    · simp [hne]
  right_inv g := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases GeneralizedDihedral.eq_rot_or_refl g with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp
    · simp [hne]

/-- Definitional expansion of `locallyQuaternionEquivLocallyDihedral`. -/
theorem locallyQuaternionEquivLocallyDihedral_def (g : LocallyQuaternionGroup) :
    locallyQuaternionEquivLocallyDihedral g =
      match g with
      | GeneralizedDicyclic.rot c => GeneralizedDihedral.rot c
      | GeneralizedDicyclic.xa c => GeneralizedDihedral.refl c := rfl

@[grind =]
theorem locallyQuaternionEquivLocallyDihedral_rot (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionEquivLocallyDihedral (GeneralizedDicyclic.rot c) =
      GeneralizedDihedral.rot c := rfl

@[grind =]
theorem locallyQuaternionEquivLocallyDihedral_xa (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionEquivLocallyDihedral (GeneralizedDicyclic.xa c) =
      GeneralizedDihedral.refl c := rfl

@[grind =]
theorem locallyQuaternionEquivLocallyDihedral_symm_rot (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionEquivLocallyDihedral.symm (GeneralizedDihedral.rot c) =
      GeneralizedDicyclic.rot c := rfl

@[grind =]
theorem locallyQuaternionEquivLocallyDihedral_symm_refl (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionEquivLocallyDihedral.symm (GeneralizedDihedral.refl c) =
      GeneralizedDicyclic.xa c := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [locallyQuaternionEquivLocallyDihedral, hne]

/-- Explicit graph isomorphism between `Group.totalCommutingGraph LocallyQuaternionGroup` and
`Group.totalCommutingGraph LocallyDihedralGroup` induced by
`locallyQuaternionEquivLocallyDihedral`. -/
def locallyQuaternionCommIsoLocallyDihedralComm :
    Group.totalCommutingGraph LocallyQuaternionGroup ≃g
      Group.totalCommutingGraph LocallyDihedralGroup where
  toEquiv := locallyQuaternionEquivLocallyDihedral
  map_rel_iff' := by
    intro u v
    simp only [Group.totalCommutingGraph_adj, ne_eq,
      locallyQuaternionEquivLocallyDihedral.injective.eq_iff]
    refine and_congr_right fun _ ↦ ?_
    rcases u with a | a <;> rcases v with b | b
    · exact iff_of_true (generalizedDihedral_commute_rot_rot a b)
        (GeneralizedDicyclic.commute_rot_rot a b)
    · exact generalizedDihedral_commute_rot_refl_iff.trans
        GeneralizedDicyclic.commute_rot_xa_iff.symm
    · exact generalizedDihedral_commute_refl_rot_iff.trans
        GeneralizedDicyclic.commute_xa_rot_iff.symm
    · exact generalizedDihedral_commute_refl_refl_iff.trans
        GeneralizedDicyclic.commute_xa_xa_iff.symm

/-- Definitional expansion of `locallyQuaternionCommIsoLocallyDihedralComm`. -/
theorem locallyQuaternionCommIsoLocallyDihedralComm_def :
    locallyQuaternionCommIsoLocallyDihedralComm.toEquiv =
      locallyQuaternionEquivLocallyDihedral := rfl

/-- Explicit graph isomorphism $\mathrm{Pow}(Q_{2^\infty}) \simeq_g \mathrm{Com}(D_{2^\infty})$
between `Group.powerGraph LocallyQuaternionGroup` and
`Group.totalCommutingGraph LocallyDihedralGroup` sending `rot c ↦ rot c` and `xa c ↦ refl c`. -/
def locallyQuaternionPowerIsoLocallyDihedralComm :
    Group.powerGraph LocallyQuaternionGroup ≃g
      Group.totalCommutingGraph LocallyDihedralGroup where
  toEquiv := locallyQuaternionEquivLocallyDihedral
  map_rel_iff' := by
    intro u v
    rw [locallyQuaternion_powerGraph_eq_totalCommutingGraph]
    exact locallyQuaternionCommIsoLocallyDihedralComm.map_rel_iff

/-- Definitional expansion of `locallyQuaternionPowerIsoLocallyDihedralComm`. -/
theorem locallyQuaternionPowerIsoLocallyDihedralComm_def :
    locallyQuaternionPowerIsoLocallyDihedralComm.toEquiv =
      locallyQuaternionEquivLocallyDihedral := rfl

@[simp, grind =]
theorem locallyQuaternionPowerIsoLocallyDihedralComm_rot
    (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionPowerIsoLocallyDihedralComm (GeneralizedDicyclic.rot c) =
      GeneralizedDihedral.rot c := rfl

@[simp, grind =]
theorem locallyQuaternionPowerIsoLocallyDihedralComm_xa
    (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionPowerIsoLocallyDihedralComm (GeneralizedDicyclic.xa c) =
      GeneralizedDihedral.refl c := rfl

@[grind =]
theorem locallyQuaternionPowerIsoLocallyDihedralComm_symm_rot
    (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionPowerIsoLocallyDihedralComm.symm (GeneralizedDihedral.rot c) =
      GeneralizedDicyclic.rot c := rfl

@[grind =]
theorem locallyQuaternionPowerIsoLocallyDihedralComm_symm_refl
    (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyQuaternionPowerIsoLocallyDihedralComm.symm (GeneralizedDihedral.refl c) =
      GeneralizedDicyclic.xa c :=
  locallyQuaternionEquivLocallyDihedral_symm_refl c

/-- The power graph of the locally quaternion group `LocallyQuaternionGroup` ($Q_{2^\infty}$) is
isomorphic to the commuting graph of the locally dihedral group `LocallyDihedralGroup`
($D_{2^\infty}$). -/
theorem nonempty_locallyQuaternion_powerGraph_iso_locallyDihedral_totalCommutingGraph :
    Nonempty (Group.powerGraph LocallyQuaternionGroup ≃g
      Group.totalCommutingGraph LocallyDihedralGroup) :=
  ⟨locallyQuaternionPowerIsoLocallyDihedralComm⟩

private lemma nonempty_equiv_nat_of_countable_infinite (α : Type*) [Countable α] [Infinite α] :
    Nonempty (α ≃ ℕ) := by
  obtain ⟨f, hf⟩ := exists_injective_nat α
  exact Function.Embedding.antisymm ⟨f, hf⟩ (Infinite.natEmbedding α)

private lemma mem_zpowers_pruferTwoInvolution_iff {w : Multiplicative (Rat.PruferGroup 2)} :
    w ∈ Subgroup.zpowers pruferTwoInvolution ↔ w = 1 ∨ w = pruferTwoInvolution := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    rw [← zpow_mod_orderOf, orderOf_pruferTwoInvolution, Nat.cast_ofNat]
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

private noncomputable def pruferCosetParam
    (p : Σ _ : Multiplicative (Rat.PruferGroup 2) ⧸ Subgroup.zpowers pruferTwoInvolution, Fin 2) :
    Multiplicative (Rat.PruferGroup 2) :=
  if p.2 = 0 then Quotient.out p.1 else Quotient.out p.1 * pruferTwoInvolution

private lemma quotientMk_pruferCosetParam
    (p : Σ _ : Multiplicative (Rat.PruferGroup 2) ⧸ Subgroup.zpowers pruferTwoInvolution, Fin 2) :
    (QuotientGroup.mk (pruferCosetParam p) :
      Multiplicative (Rat.PruferGroup 2) ⧸ Subgroup.zpowers pruferTwoInvolution) = p.1 := by
  rcases p with ⟨q, i⟩
  have hout : (QuotientGroup.mk (Quotient.out q) :
      Multiplicative (Rat.PruferGroup 2) ⧸ Subgroup.zpowers pruferTwoInvolution) = q :=
    Quotient.out_eq q
  fin_cases i
  · exact hout
  · change QuotientGroup.mk (Quotient.out q * pruferTwoInvolution) = q
    rw [QuotientGroup.mk_mul, hout,
      (QuotientGroup.eq_one_iff pruferTwoInvolution).mpr (Subgroup.mem_zpowers _), mul_one]

private lemma pruferCosetParam_bijective : Function.Bijective pruferCosetParam := by
  refine ⟨fun p₁ p₂ h ↦ ?_, fun c ↦ ?_⟩
  · have hq : p₁.1 = p₂.1 := by
      rw [← quotientMk_pruferCosetParam p₁, ← quotientMk_pruferCosetParam p₂, h]
    rcases p₁ with ⟨q₁, i₁⟩
    rcases p₂ with ⟨q₂, i₂⟩
    dsimp only at hq
    subst hq
    fin_cases i₁ <;> fin_cases i₂
    · rfl
    · change Quotient.out q₁ = Quotient.out q₁ * pruferTwoInvolution at h
      have hz1 : pruferTwoInvolution = 1 :=
        mul_left_cancel (a := Quotient.out q₁) (by rw [mul_one]; exact h.symm)
      exact (pruferTwoInvolution_ne_one hz1).elim
    · change Quotient.out q₁ * pruferTwoInvolution = Quotient.out q₁ at h
      have hz1 : pruferTwoInvolution = 1 :=
        mul_left_cancel (a := Quotient.out q₁) (by rw [mul_one]; exact h)
      exact (pruferTwoInvolution_ne_one hz1).elim
    · rfl
  · let q : Multiplicative (Rat.PruferGroup 2) ⧸ Subgroup.zpowers pruferTwoInvolution :=
      QuotientGroup.mk c
    have hmk : (QuotientGroup.mk (Quotient.out q) :
        Multiplicative (Rat.PruferGroup 2) ⧸ Subgroup.zpowers pruferTwoInvolution) =
        QuotientGroup.mk c := Quotient.out_eq q
    have hmem : (Quotient.out q)⁻¹ * c ∈ Subgroup.zpowers pruferTwoInvolution :=
      QuotientGroup.eq.mp hmk
    rcases mem_zpowers_pruferTwoInvolution_iff.mp hmem with h1 | hz
    · refine ⟨⟨q, 0⟩, ?_⟩
      change Quotient.out q = c
      calc
        Quotient.out q = Quotient.out q * ((Quotient.out q)⁻¹ * c) := by rw [h1, mul_one]
        _ = c := mul_inv_cancel_left (Quotient.out q) c
    · refine ⟨⟨q, 1⟩, ?_⟩
      change Quotient.out q * pruferTwoInvolution = c
      calc
        Quotient.out q * pruferTwoInvolution
          = Quotient.out q * ((Quotient.out q)⁻¹ * c) := by rw [hz]
        _ = c := mul_inv_cancel_left (Quotient.out q) c

private def sigmaSumCongrLeft {ι κ V : Type*} (e : ι ≃ κ) (G : SimpleGraph V) :
    SimpleGraph.sigmaSum (fun _ : ι ↦ G) ≃g SimpleGraph.sigmaSum (fun _ : κ ↦ G) where
  toEquiv :=
    { toFun := fun p ↦ ⟨e p.1, p.2⟩
      invFun := fun p ↦ ⟨e.symm p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_rel_iff' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    change (SimpleGraph.sigmaSum (fun _ : κ ↦ G)).Adj ⟨e i₁, u₁⟩ ⟨e i₂, u₂⟩ ↔
      (SimpleGraph.sigmaSum (fun _ : ι ↦ G)).Adj ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    simp only [SimpleGraph.sigmaSum_adj]
    refine ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨h, hadj⟩ ↦ ?_⟩
    · have hi : i₁ = i₂ := e.injective h
      subst hi
      exact ⟨rfl, hadj⟩
    · subst h
      exact ⟨rfl, hadj⟩

/-- Structural graph-join decomposition of `Group.totalCommutingGraph LocallyDihedralGroup`:
$\mathrm{Com}(D_{2^\infty}) \cong (K_\infty \sqcup \infty K_2) \nabla K_2$, where the two central
rotations `{rot 1, rot pruferTwoInvolution}` form the universal `K₂`, the remaining countably
infinitely many rotations induce `K_∞`, and the reflections partition into countably infinitely
many disjoint commuting pairs `{refl c, refl (c * pruferTwoInvolution)}`. -/
theorem nonempty_locallyDihedral_totalCommutingGraph_iso_join :
    Nonempty (Group.totalCommutingGraph LocallyDihedralGroup ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g
        SimpleGraph.sigmaSum (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2))) := by
  classical
  let P := Multiplicative (Rat.PruferGroup 2)
  let z := pruferTwoInvolution
  let Z : Subgroup P := Subgroup.zpowers z
  let SRot := {c : P // c ≠ 1 ∧ c ≠ z}
  have hSRot_cnt : Countable SRot := Subtype.val_injective.countable
  have hSRot_inf : Infinite SRot := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ (⟨pruferTwoGen (n + 2), ?_, ?_⟩ : SRot)) fun m n hmn ↦ ?_
    · intro h1
      have hord := orderOf_pruferTwoGen (n + 2)
      rw [h1, orderOf_one] at hord
      have : 4 ≤ 2 ^ (n + 2) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · intro hz
      have hord := orderOf_pruferTwoGen (n + 2)
      rw [hz, orderOf_pruferTwoInvolution] at hord
      have : 4 ≤ 2 ^ (n + 2) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hval : pruferTwoGen (m + 2) = pruferTwoGen (n + 2) := congrArg Subtype.val hmn
      have hord := (orderOf_pruferTwoGen (m + 2)).symm.trans
        ((congrArg orderOf hval).trans (orderOf_pruferTwoGen (n + 2)))
      have h2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hord
      omega
  have hQuot_cnt : Countable (P ⧸ Z) := QuotientGroup.mk_surjective.countable
  have hQuot_inf : Infinite (P ⧸ Z) := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ (QuotientGroup.mk (pruferTwoGen (n + 2)) : P ⧸ Z)) fun m n hmn ↦ ?_
    have hmem : (pruferTwoGen (m + 2))⁻¹ * pruferTwoGen (n + 2) ∈ Z :=
      QuotientGroup.eq.mp hmn
    have hsq1 : ((pruferTwoGen (m + 2))⁻¹ * pruferTwoGen (n + 2)) ^ 2 = 1 :=
      (sq_eq_one_pruferTwo_iff _).mpr (mem_zpowers_pruferTwoInvolution_iff.mp hmem)
    rw [mul_pow, inv_pow, inv_mul_eq_one, pruferTwoGen_succ_sq, pruferTwoGen_succ_sq] at hsq1
    have hord := (orderOf_pruferTwoGen (m + 1)).symm.trans
      ((congrArg orderOf hsq1).trans (orderOf_pruferTwoGen (n + 1)))
    have h2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hord
    omega
  obtain ⟨eRot⟩ := nonempty_equiv_nat_of_countable_infinite SRot
  obtain ⟨eQuot⟩ := nonempty_equiv_nat_of_countable_infinite (P ⧸ Z)
  let M₀ : SimpleGraph ((SRot ⊕ (Σ _ : P ⧸ Z, Fin 2)) ⊕ Fin 2) :=
    ((⊤ : SimpleGraph SRot) ⊕g
      SimpleGraph.sigmaSum (fun _ : P ⧸ Z ↦ (⊤ : SimpleGraph (Fin 2)))).join
    (⊤ : SimpleGraph (Fin 2))
  let toLD : ((SRot ⊕ (Σ _ : P ⧸ Z, Fin 2)) ⊕ Fin 2) → LocallyDihedralGroup
    | Sum.inl (Sum.inl c) => GeneralizedDihedral.rot c.1
    | Sum.inl (Sum.inr p) => GeneralizedDihedral.refl (pruferCosetParam p)
    | Sum.inr i => GeneralizedDihedral.rot (if i = 0 then 1 else z)
  have htoLD_bij : Function.Bijective toLD := by
    refine ⟨?_, ?_⟩
    · rintro ((c₁ | p₁) | i₁) ((c₂ | p₂) | i₂) h
      · exact congrArg (Sum.inl ∘ Sum.inl)
          (Subtype.ext (GeneralizedDihedral.rot_inj.mp h))
      · exact (GeneralizedDihedral.rot_ne_refl _ _ h).elim
      · have hc := GeneralizedDihedral.rot_inj.mp h
        fin_cases i₂
        · exact (c₁.2.1 hc).elim
        · exact (c₁.2.2 hc).elim
      · exact (GeneralizedDihedral.refl_ne_rot _ _ h).elim
      · exact congrArg (Sum.inl ∘ Sum.inr)
          (pruferCosetParam_bijective.1 (GeneralizedDihedral.refl_inj.mp h))
      · exact (GeneralizedDihedral.refl_ne_rot _ _ h).elim
      · have hc := (GeneralizedDihedral.rot_inj.mp h).symm
        fin_cases i₁
        · exact (c₂.2.1 hc).elim
        · exact (c₂.2.2 hc).elim
      · exact (GeneralizedDihedral.rot_ne_refl _ _ h).elim
      · have hc := GeneralizedDihedral.rot_inj.mp h
        fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exact (pruferTwoInvolution_ne_one hc.symm).elim
        · exact (pruferTwoInvolution_ne_one hc).elim
        · rfl
    · intro g
      rcases GeneralizedDihedral.eq_rot_or_refl g with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · by_cases hc1 : c = 1
        · subst hc1; exact ⟨Sum.inr 0, rfl⟩
        · by_cases hcz : c = z
          · subst hcz; exact ⟨Sum.inr 1, rfl⟩
          · exact ⟨Sum.inl (Sum.inl ⟨c, hc1, hcz⟩), rfl⟩
      · obtain ⟨p, hp⟩ := pruferCosetParam_bijective.2 c
        exact ⟨Sum.inl (Sum.inr p), congrArg GeneralizedDihedral.refl hp⟩
  let eV := Equiv.ofBijective toLD htoLD_bij
  have hcenter : ∀ i : Fin 2,
      toLD (Sum.inr i) ∈ Subgroup.center LocallyDihedralGroup := by
    intro i
    fin_cases i
    · change GeneralizedDihedral.rot (1 : P) ∈ Subgroup.center LocallyDihedralGroup
      rw [GeneralizedDihedral.mem_center_rot_iff]
      exact one_pow 2
    · change GeneralizedDihedral.rot z ∈ Subgroup.center LocallyDihedralGroup
      rw [GeneralizedDihedral.mem_center_rot_iff]
      exact Fact.out
  have hcomm_center_right : ∀ (g : LocallyDihedralGroup) (i : Fin 2),
      Commute g (toLD (Sum.inr i)) := fun g i ↦
    Subgroup.mem_center_iff.mp (hcenter i) g
  have hcomm_center_left : ∀ (i : Fin 2) (g : LocallyDihedralGroup),
      Commute (toLD (Sum.inr i)) g := fun i g ↦
    (hcomm_center_right g i).symm
  let iso₀ : M₀ ≃g Group.totalCommutingGraph LocallyDihedralGroup :=
    { toEquiv := eV
      map_rel_iff' := by
        intro x y
        change (Group.totalCommutingGraph LocallyDihedralGroup).Adj (toLD x) (toLD y) ↔ M₀.Adj x y
        rw [Group.totalCommutingGraph_adj, ne_eq, htoLD_bij.1.eq_iff]
        rcases x with ((c₁ | p₁) | i₁) <;> rcases y with ((c₂ | p₂) | i₂)
        · dsimp only [M₀]
          rw [SimpleGraph.join_adj_inl, SimpleGraph.sum_adj_inl, SimpleGraph.top_adj]
          simp only [ne_eq, Sum.inl.injEq]
          exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, generalizedDihedral_commute_rot_rot c₁.1 c₂.1⟩⟩
        · have hfalse : ¬ M₀.Adj (Sum.inl (Sum.inl c₁)) (Sum.inl (Sum.inr p₂)) := by
            dsimp only [M₀]
            simp [SimpleGraph.join_adj_inl]
          refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ (hfalse h).elim⟩
          dsimp [toLD] at hc
          have hsq := generalizedDihedral_commute_rot_refl_iff.mp hc
          rcases (sq_eq_one_pruferTwo_iff c₁.1).mp hsq with h1 | hz
          · exact (c₁.2.1 h1).elim
          · exact (c₁.2.2 hz).elim
        · have htrue : M₀.Adj (Sum.inl (Sum.inl c₁)) (Sum.inr i₂) :=
            SimpleGraph.join_adj_inl_inr _ _
          exact ⟨fun _ ↦ htrue, fun _ ↦ ⟨by simp, hcomm_center_right _ i₂⟩⟩
        · have hfalse : ¬ M₀.Adj (Sum.inl (Sum.inr p₁)) (Sum.inl (Sum.inl c₂)) := by
            dsimp only [M₀]
            simp [SimpleGraph.join_adj_inl]
          refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun h ↦ (hfalse h).elim⟩
          dsimp [toLD] at hc
          have hsq := generalizedDihedral_commute_refl_rot_iff.mp hc
          rcases (sq_eq_one_pruferTwo_iff c₂.1).mp hsq with h1 | hz
          · exact (c₂.2.1 h1).elim
          · exact (c₂.2.2 hz).elim
        · dsimp only [M₀]
          rw [SimpleGraph.join_adj_inl, SimpleGraph.sum_adj_inr]
          simp only [Sum.inl.injEq, Sum.inr.injEq]
          have hcomm_iff : Commute (toLD (Sum.inl (Sum.inr p₁))) (toLD (Sum.inl (Sum.inr p₂))) ↔
              p₁.1 = p₂.1 := by
            dsimp [toLD]
            rw [generalizedDihedral_commute_refl_refl_iff]
            have hinv_sq : (pruferCosetParam p₁ * (pruferCosetParam p₂)⁻¹) ^ 2 = 1 ↔
                ((pruferCosetParam p₁)⁻¹ * pruferCosetParam p₂) ^ 2 = 1 := by
              have heq_inv : pruferCosetParam p₁ * (pruferCosetParam p₂)⁻¹ =
                  ((pruferCosetParam p₁)⁻¹ * pruferCosetParam p₂)⁻¹ := by
                rw [mul_inv_rev, inv_inv, mul_comm]
              rw [heq_inv, inv_pow, inv_eq_one]
            rw [hinv_sq, sq_eq_one_pruferTwo_iff, ← mem_zpowers_pruferTwoInvolution_iff,
              ← QuotientGroup.eq, quotientMk_pruferCosetParam, quotientMk_pruferCosetParam]
          rw [hcomm_iff]
          rcases p₁ with ⟨q₁, j₁⟩
          rcases p₂ with ⟨q₂, j₂⟩
          refine ⟨fun ⟨hne, hq⟩ ↦ ?_, ?_⟩
          · dsimp only at hq
            subst hq
            rw [SimpleGraph.sigmaSum_adj_mk_same, SimpleGraph.top_adj]
            exact fun hj ↦ hne (congrArg (Sigma.mk q₁) hj)
          · rw [SimpleGraph.sigmaSum_adj]
            rintro ⟨hq, hadj'⟩
            dsimp only at hq
            subst hq
            rw [SimpleGraph.top_adj] at hadj'
            exact ⟨fun h ↦ hadj' (eq_of_heq (Sigma.mk.inj_iff.mp h).2), rfl⟩
        · have htrue : M₀.Adj (Sum.inl (Sum.inr p₁)) (Sum.inr i₂) :=
            SimpleGraph.join_adj_inl_inr _ _
          exact ⟨fun _ ↦ htrue, fun _ ↦ ⟨by simp, hcomm_center_right _ i₂⟩⟩
        · have htrue : M₀.Adj (Sum.inr i₁) (Sum.inl (Sum.inl c₂)) :=
            SimpleGraph.join_adj_inr_inl _ _
          exact ⟨fun _ ↦ htrue, fun _ ↦ ⟨by simp, hcomm_center_left i₁ _⟩⟩
        · have htrue : M₀.Adj (Sum.inr i₁) (Sum.inl (Sum.inr p₂)) :=
            SimpleGraph.join_adj_inr_inl _ _
          exact ⟨fun _ ↦ htrue, fun _ ↦ ⟨by simp, hcomm_center_left i₁ _⟩⟩
        · dsimp only [M₀]
          rw [SimpleGraph.join_adj_inr, SimpleGraph.top_adj]
          simp only [ne_eq, Sum.inr.injEq]
          exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, generalizedDihedral_commute_rot_rot _ _⟩⟩ }
  let isoReindex : M₀ ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g
        SimpleGraph.sigmaSum (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) :=
    SimpleGraph.Iso.joinCongr
      (SimpleGraph.Iso.sumCongr (SimpleGraph.Iso.completeGraph eRot)
        (sigmaSumCongrLeft eQuot (⊤ : SimpleGraph (Fin 2))))
      SimpleGraph.Iso.refl
  exact ⟨iso₀.symm.trans isoReindex⟩

/-- Structural graph-join decomposition of `Group.powerGraph LocallyQuaternionGroup`:
$\mathrm{Pow}(Q_{2^\infty}) \cong (K_\infty \sqcup \infty K_2) \nabla K_2$. -/
theorem nonempty_locallyQuaternion_powerGraph_iso_join :
    Nonempty (Group.powerGraph LocallyQuaternionGroup ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g
        SimpleGraph.sigmaSum (fun _ : ℕ ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2))) := by
  obtain ⟨iso⟩ := nonempty_locallyDihedral_totalCommutingGraph_iso_join
  exact ⟨locallyQuaternionPowerIsoLocallyDihedralComm.trans iso⟩

/-- Affirmative infinite-group answer to P. J. Cameron's first question: there exist infinite
non-isomorphic groups `G` and `H` (namely $Q_{2^\infty}$ and $D_{2^\infty}$) such that
`Group.powerGraph G` is isomorphic to `Group.totalCommutingGraph H`. -/
theorem exists_infinite_nonisomorphic_powerGraph_iso_totalCommutingGraph :
    ∃ (G H : Type) (_ : Group G) (_ : Group H),
      Infinite G ∧ Infinite H ∧ ¬ Nonempty (G ≃* H) ∧
        Nonempty (Group.powerGraph G ≃g Group.totalCommutingGraph H) :=
  ⟨LocallyQuaternionGroup, LocallyDihedralGroup, inferInstance, inferInstance,
    infinite_locallyQuaternionGroup, inferInstance,
    not_nonempty_mulEquiv_locallyQuaternion_locallyDihedral,
    nonempty_locallyQuaternion_powerGraph_iso_locallyDihedral_totalCommutingGraph⟩

end Theorem4AndJoin

end Papers.arxiv_2410_10401
