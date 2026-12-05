module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander W. Byard, Brian Cai, Nathan P.
   Jones, Lucy H. Vuong, David N. Yetter, "On Profinite Quandles", arXiv:2406.15387v1,
   https://arxiv.org/abs/2406.15387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15387.Basic
public import Papers.arxiv_2406_15387.Connected
public import Papers.arxiv_2406_15387.Constructions
public import Papers.arxiv_2406_15387.Examples
public import Papers.arxiv_2406_15387.InverseSystem
public import Papers.arxiv_2406_15387.ProfiniteInn

import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Takasaki Profinite Quandle Witnesses and Coset Sharpness Counterexamples

Concrete profinite Takasaki quandle witnesses and hypothesis-sharpness counterexamples for the
coset characterization of profinitely connected quandles from Byard, Cai, Jones, Vuong, and Yetter,
*On Profinite Quandles* (`arXiv:2406.15387v1`), proved under standard Lean axioms:

1. **Faithful `ProfiniteInn`-action witness (`Quandle.AddCore ℤ_[3]`)**: `Quandle.AddCore ℤ_[3]`
   is infinite, profinite, algebraically connected, and profinitely connected, with injective
   `profiniteInnToRightAut (Quandle.AddCore ℤ_[3])`, instantiating the Section 5 coset
   characterization and right-coset reconstruction theorems end-to-end.
2. **Non-faithful `ProfiniteInn`-action counterexample (`TakasakiProdThree`)**: On
   `TakasakiProdThree := ℕ → Quandle.AddCore (ZMod 3)`, a discontinuous `ZMod 3`-linear functional
   vanishing on eventually-zero sequences separates a cluster point of prefix translations from the
   all-ones translation in `ProfiniteInn TakasakiProdThree`, giving `k ≠ 1` acting as the identity
   on `TakasakiProdThree` that commutes with *no* `s` acting as `x ↦ rAct x 0`.
3. **Dense non-closed subgroup counterexample (`PadicTwoCosetQuandle`)**: For
   `PadicTwoMulGroup := Multiplicative ℤ_[2]`, `padicTwoGen := Multiplicative.ofAdd 1`, and
   `padicTwoIntSubgroup := Subgroup.zpowers padicTwoGen`, coset-representative conjugates
   topologically generate `PadicTwoMulGroup`, yet `PadicTwoCosetQuandle` is neither Hausdorff nor
   profinite under the quotient topology and admits no profinitely connected profinite topology.

## Main declarations

- `instInfiniteAddCorePadicThree`, `isProfiniteQuandle_addCore_padicThree`,
  `isAlgConnected_addCore_padicThree`, `isProfinitelyConnected_addCore_padicThree`,
  `padicThreeTrans`, `injective_profiniteInnToRightAut_addCore_padicThree`,
  `padicThreeZeroStabilizer_ne_top`, `padicThreeConnected_characterization`,
  `padicThreeRightCosetTopQuandleEquiv`, `padicThreeRightCoset_isProfiniteAndConnected`.
- `instIsProfiniteQuandleAddCoreZMod`, `TakasakiProdThree`, `takasakiProdZero`,
  `instInfiniteTakasakiProdThree`, `isProfiniteQuandle_takasakiProdThree`,
  `isAlgConnected_takasakiProdThree`, `isProfinitelyConnected_takasakiProdThree`,
  `eventuallyZeroZModThree`, `tailLinearForm`,
  `exists_nontrivial_act_id_noncomm_takasakiProdThree`,
  `not_injective_profiniteInnToRightAut_takasakiProdThree`,
  `not_isCentralInSubgroup_profiniteSymmInn_takasakiProdThree`.
- `PadicTwoMulGroup`, `padicTwoGen`, `padicTwoIntSubgroup`, `PadicTwoCosetQuandle`,
  `padicTwoIntSubgroup_ne_top`, `dense_padicTwoIntSubgroup`, `padicTwoCosetRep`,
  `bijective_mk_padicTwoCosetRep`, `topologicallyGenerates_padicTwoCosetConj`,
  `not_t2Space_padicTwoCosetQuandle`, `not_isProfiniteQuandle_padicTwoCosetQuandle`,
  `nontrivial_padicTwoCosetQuandle`, `isTrivial_padicTwoCosetQuandle`,
  `subsingleton_profiniteInn_padicTwoCosetQuandle`,
  `not_exists_profiniteTopology_isProfinitelyConnected_padicTwoCosetQuandle`.

## Source correspondence

- `main.tex` (`arXiv:2406.15387v1`, Section 5, lines 1246–1349):
  intended-domain witness for Theorem 5.3 (`injective_profiniteInnToRightAut_addCore_padicThree`)
  and hypothesis-sharpness counterexamples for Theorem 5.3 (`TakasakiProdThree`) and Theorem 5.6
  (`PadicTwoCosetQuandle`).

## Formalization notes

In Section 5 of `arXiv:2406.15387v1`:
1. Lines 1258–1268 (Theorem 5.3) infer centrality of `|Hh| ∈ Z(H)` from equality of actions on `Q`;
   without faithfulness of `\widehat{\mathrm{Inn}(Q)} → \mathrm{Aut}(Q)`, this holds only modulo
   the action kernel (`exists_nontrivial_act_id_noncomm_takasakiProdThree`).
2. Lines 1318–1349 (Theorem 5.6) omit closedness of `H ≤ G` from the statement while using it on
   line 1340 (`not_isProfiniteQuandle_padicTwoCosetQuandle`,
   `not_exists_profiniteTopology_isProfinitelyConnected_padicTwoCosetQuandle`).
-/

public section

open scoped Quandles Topology

namespace Papers.arxiv_2406_15387

private instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma isUnit_natCast_padicInt_of_not_dvd {p m : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m) :
    IsUnit (m : ℤ_[p]) := by
  by_contra hnu
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at hnu
  have hdvd : (p ^ 1 : ℤ) ∣ (m : ℤ) :=
    (PadicInt.pow_p_dvd_int_iff (p := p) 1 (m : ℤ)).mp (by simpa using hnu)
  exact hm (Int.natCast_dvd_natCast.mp (by simpa using hdvd))

private lemma exists_pow_three_mul_not_dvd :
    ∀ n : ℕ, n ≠ 0 → ∃ k m : ℕ, n = 3 ^ k * m ∧ ¬ 3 ∣ m := fun n ↦
  Nat.strong_induction_on n fun n ih hn ↦ by
    by_cases hd : 3 ∣ n
    · obtain ⟨n', rfl⟩ := hd
      obtain ⟨k, m, rfl, hm⟩ := ih n' (by omega) (fun h0 ↦ hn (by simp [h0]))
      exact ⟨k + 1, m, by ring, hm⟩
    · exact ⟨0, n, by simp, hd⟩

/-! ### 1. Faithful `ProfiniteInn`-Action on `Quandle.AddCore ℤ_[3]` -/

section PadicThreeTakasaki

/-- `Quandle.AddCore ℤ_[3]` is infinite. -/
scoped instance instInfiniteAddCorePadicThree : Infinite (Quandle.AddCore ℤ_[3]) :=
  Infinite.of_injective (fun n : ℕ ↦ Quandle.AddCore.ofVal (n : ℤ_[3])) fun _ _ h ↦
    Nat.cast_injective (congrArg Quandle.AddCore.val h)

/-- `Quandle.AddCore ℤ_[3]` is a profinite quandle. -/
theorem isProfiniteQuandle_addCore_padicThree : IsProfiniteQuandle (Quandle.AddCore ℤ_[3]) :=
  (isProfiniteQuandle_addCore_padicInt 3).1

private noncomputable def padicThreeTwoUnit : ℤ_[3]ˣ :=
  (isUnit_natCast_padicInt_of_not_dvd (p := 3) (m := 2) (by omega)).unit
private noncomputable def padicThreeInvTwo : ℤ_[3] := ((padicThreeTwoUnit⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
private lemma two_mul_padicThreeInvTwo : (2 : ℤ_[3]) * padicThreeInvTwo = 1 := by
  have h := Units.mul_inv padicThreeTwoUnit
  change (((2 : ℕ) : ℤ_[3]) * padicThreeInvTwo) = 1 at h; simpa using h

/-- The `3`-adic Takasaki quandle `Quandle.AddCore ℤ_[3]` is algebraically connected. -/
theorem isAlgConnected_addCore_padicThree : IsAlgConnected (Quandle.AddCore ℤ_[3]) := by
  refine ⟨inferInstance, fun x y ↦ ⟨symmInn (.ofVal (padicThreeInvTwo * (x.val + y.val))),
    Quandle.AddCore.ext ?_⟩⟩
  simp only [rInnSmul_symmInn, rAct_addCore, Quandle.AddCore.val_ofVal, two_nsmul]
  linear_combination (x.val + y.val) * two_mul_padicThreeInvTwo

/-- The `3`-adic Takasaki quandle `Quandle.AddCore ℤ_[3]` is profinitely connected. -/
theorem isProfinitelyConnected_addCore_padicThree :
    IsProfinitelyConnected (Quandle.AddCore ℤ_[3]) :=
  isAlgConnected_addCore_padicThree.isProfinitelyConnected

private lemma exists_signed_affine_rightInn_addCore_padicThree
    (g : RightInn (Quandle.AddCore ℤ_[3])) :
    ∃ ε b : ℤ_[3], (ε = 1 ∨ ε = -1) ∧
      ∀ x : ℤ_[3], rInnSmul (.ofVal x) g = .ofVal (ε * x + b) := by
  have hg : g ∈ Subgroup.closure
      (Set.range (symmInn : Quandle.AddCore ℤ_[3] → RightInn (Quandle.AddCore ℤ_[3]))) := by
    rw [RightInn.closure_range_symmInn]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hv =>
    obtain ⟨y, rfl⟩ := hv; refine ⟨-1, 2 * y.val, Or.inr rfl, fun x ↦ Quandle.AddCore.ext ?_⟩
    simp only [rInnSmul_symmInn, rAct_addCore, Quandle.AddCore.val_ofVal, two_nsmul]; ring
  | one => exact ⟨1, 0, Or.inl rfl, fun x ↦ Quandle.AddCore.ext (by simp)⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, b₁, hε₁, h₁⟩ := ih₁; obtain ⟨ε₂, b₂, hε₂, h₂⟩ := ih₂
    refine ⟨ε₂ * ε₁, ε₂ * b₁ + b₂, ?_, fun x ↦ ?_⟩
    · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
    · rw [rInnSmul_mul, h₁, h₂]; exact Quandle.AddCore.ext (by dsimp; ring)
  | inv g₀ _ ih =>
    obtain ⟨ε, b, hε, h₀⟩ := ih
    have hsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
    refine ⟨ε, -ε * b, hε, fun y ↦ ?_⟩
    have hact : rInnSmul (.ofVal (ε * y + -ε * b)) g₀ = .ofVal y := by
      rw [h₀]; exact Quandle.AddCore.ext (by dsimp; linear_combination (y - b) * hsq)
    simpa [rInnSmul_inv_cancel] using congrArg (fun q ↦ rInnSmul q g₀⁻¹) hact |>.symm

/-- Translation homomorphism `Multiplicative ℤ_[3] →* RightInn (Quandle.AddCore ℤ_[3])` sending
`ofAdd t` to `x ↦ x + t` realized as `symmInn (ofVal 0) * symmInn (ofVal (2⁻¹ * t))`. -/
noncomputable def padicThreeTrans :
    Multiplicative ℤ_[3] →* RightInn (Quandle.AddCore ℤ_[3]) where
  toFun t := symmInn (.ofVal 0) * symmInn (.ofVal (padicThreeInvTwo * t.toAdd))
  map_one' := RightInn.ext_rInnSmul fun q ↦ Quandle.AddCore.ext <| by
    simp only [toAdd_one, mul_zero, rInnSmul_mul, rInnSmul_symmInn, rAct_addCore,
      Quandle.AddCore.val_ofVal, smul_zero, zero_sub, sub_neg_eq_add, zero_add, rInnSmul_one]
  map_mul' t₁ t₂ := RightInn.ext_rInnSmul fun q ↦ Quandle.AddCore.ext <| by
    simp only [toAdd_mul, rInnSmul_mul, rInnSmul_symmInn, rAct_addCore, Quandle.AddCore.val_ofVal,
      smul_zero, zero_sub, two_nsmul]; ring

/-- Pointwise action of `padicThreeTrans (Multiplicative.ofAdd t)` on `Quandle.AddCore ℤ_[3]`. -/
@[grind =] theorem rInnSmul_padicThreeTrans (x t : ℤ_[3]) :
    rInnSmul (.ofVal x) (padicThreeTrans (Multiplicative.ofAdd t)) = .ofVal (x + t) := by
  refine Quandle.AddCore.ext ?_
  simp only [padicThreeTrans, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, rInnSmul_mul,
    rInnSmul_symmInn, rAct_addCore, Quandle.AddCore.val_ofVal, smul_zero, zero_sub, two_nsmul]
  linear_combination t * two_mul_padicThreeInvTwo

private lemma padicThreeAddCoreSystem_isSurjective :
    (padicIntZModSystem 3).addCoreSystem.IsSurjective := fun m n h y ↦ by
  let z : ZMod (3 ^ (m + 1)) := y.val
  refine ⟨.ofVal (z.val : ZMod (3 ^ (n + 1))), Quandle.AddCore.ext ?_⟩
  change ZMod.castHom (pow_dvd_pow 3 (Nat.add_le_add_right h 1)) (ZMod (3 ^ (m + 1)))
    (z.val : ZMod (3 ^ (n + 1))) = z
  rw [map_natCast, ZMod.natCast_zmod_val]

private noncomputable def padicThreeLimitTopEquiv :
    TopQuandleEquiv (Quandle.AddCore ℤ_[3]) (padicIntZModSystem 3).addCoreSystem.Limit :=
  (addCoreTopMapEquiv (padicIntContinuousAddEquivLimit 3)).trans
    (padicIntZModSystem 3).addCoreLimitEquiv

private lemma padicThreeAddCoreSystem_surjective_proj (k : ℕ) :
    Function.Surjective ((padicIntZModSystem 3).addCoreSystem.proj k) := fun y ↦ by
  let z : ZMod (3 ^ (k + 1)) := y.val
  refine ⟨padicThreeLimitTopEquiv (.ofVal (z.val : ℤ_[3])), Quandle.AddCore.ext ?_⟩
  change PadicInt.toZModPow (k + 1) (z.val : ℤ_[3]) = z
  rw [map_natCast, ZMod.natCast_zmod_val]

private lemma neg_one_ne_one_zmod_pow_three (k : ℕ) :
    (-1 : ZMod (3 ^ (k + 1))) ≠ (1 : ZMod (3 ^ (k + 1))) := fun h ↦ by
  have htwo : ((2 : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
    calc ((2 : ℕ) : ZMod (3 ^ (k + 1))) = 1 + 1 := by norm_num
      _ = (-1) + 1 := congrArg (· + 1) h.symm
      _ = 0 := neg_add_cancel 1
  have hdvd : 3 ^ (k + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (3 ^ (k + 1))).mp htwo
  exact absurd ((dvd_pow_self 3 (Nat.succ_ne_zero k)).trans hdvd) (by omega)

/-- The profinite inner automorphism group `ProfiniteInn (Quandle.AddCore ℤ_[3])` acts faithfully on
`Quandle.AddCore ℤ_[3]`: `profiniteInnToRightAut (Quandle.AddCore ℤ_[3])` is injective. -/
theorem injective_profiniteInnToRightAut_addCore_padicThree :
    Function.Injective (profiniteInnToRightAut (Quandle.AddCore ℤ_[3])) := by
  let D := (padicIntZModSystem 3).addCoreSystem
  have hsurj : D.IsSurjective := padicThreeAddCoreSystem_isSurjective
  have hproj : ∀ k : ℕ, Function.Surjective (D.proj k) := padicThreeAddCoreSystem_surjective_proj
  let e := padicThreeLimitTopEquiv
  let F : ProfiniteInn (Quandle.AddCore ℤ_[3]) →ₜ* ProfiniteInnDiagram D hsurj :=
    profiniteInnToDiagramOfEquiv D hsurj hproj e.toShelfEquiv
  have hF_inj : Function.Injective F :=
    TauCeti.ProfiniteCompletion.injective_continuousMonoidHom_of_forall_exists_nhds_one_comap_le
      (RightInn (Quandle.AddCore ℤ_[3])) F fun H ↦ by
      let M : Subgroup (Multiplicative ℤ_[3]) := H.toSubgroup.comap padicThreeTrans
      have _ : M.FiniteIndex := inferInstance
      obtain ⟨k, m, hnm, hm⟩ := exists_pow_three_mul_not_dvd M.index Subgroup.index_ne_zero
      have hu : IsUnit (m : ℤ_[3]) := isUnit_natCast_padicInt_of_not_dvd hm
      refine ⟨(D.rightInnSystem hsurj).proj k ⁻¹' {1},
        ((D.rightInnSystem hsurj).isOpen_preimage_proj_singleton k 1).mem_nhds rfl, fun g hgU ↦ ?_⟩
      change F (toProfiniteInn g) ∈ (D.rightInnSystem hsurj).proj k ⁻¹' {1} at hgU
      rw [Set.mem_preimage, Set.mem_singleton_iff,
        profiniteInnToDiagramOfEquiv_toProfiniteInn] at hgU
      have hg_coord : RightInn.map (D.proj k) (hproj k)
          (RightInn.mulEquivCongr e.toShelfEquiv g) = 1 := hgU
      obtain ⟨ε, b, hε, hg_act⟩ := exists_signed_affine_rightInn_addCore_padicThree g
      have hmod : ∀ x : ℤ_[3],
          PadicInt.toZModPow (k + 1) (ε * x + b) = PadicInt.toZModPow (k + 1) x := fun x ↦ by
        have h1 := RightInn.rInnSmul_map (D.proj k) (hproj k) (e.toShelfEquiv (.ofVal x))
          (RightInn.mulEquivCongr e.toShelfEquiv g)
        rw [hg_coord, rInnSmul_one, RightInn.rInnSmul_mulEquivCongr, hg_act] at h1
        exact congrArg Quandle.AddCore.val h1.symm
      have hb0 : PadicInt.toZModPow (k + 1) b = 0 := by simpa using hmod 0
      have hε1 : ε = 1 := by
        rcases hε with rfl | rfl; · rfl
        have hm1 := hmod 1; simp only [neg_one_mul, map_add, map_neg, map_one, hb0, add_zero] at hm1
        exact (neg_one_ne_one_zmod_pow_three k hm1).elim
      subst hε1
      have hg_eq : g = padicThreeTrans (Multiplicative.ofAdd b) := RightInn.ext_rInnSmul fun q ↦ by
        rw [← q.ofVal_val, hg_act, one_mul, rInnSmul_padicThreeTrans]
      have hb_ker : b ∈ RingHom.ker (PadicInt.toZModPow (k + 1)) := hb0
      rw [PadicInt.ker_toZModPow] at hb_ker
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb_ker
      let uInv : ℤ_[3] := ((hu.unit⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
      let z : ℤ_[3] := uInv * (3 * c)
      have hinv : (m : ℤ_[3]) * uInv = 1 := by
        simpa only [uInv, IsUnit.unit_spec] using Units.mul_inv hu.unit
      have hbz : (M.index : ℤ_[3]) * z = b := by
        rw [hnm, hc]; push_cast; linear_combination (3 : ℤ_[3]) ^ (k + 1) * c * hinv
      let _ : Fintype (Multiplicative ℤ_[3] ⧸ M) := Subgroup.fintypeQuotientOfFiniteIndex
      have hpow : (Multiplicative.ofAdd z) ^ M.index ∈ M := by
        have hcard : M.index = Fintype.card (Multiplicative ℤ_[3] ⧸ M) := Nat.card_eq_fintype_card
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hcard]; exact pow_card_eq_one
      have hpow_eq : (Multiplicative.ofAdd z) ^ M.index = Multiplicative.ofAdd b :=
        Multiplicative.toAdd.injective
          (by rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, hbz])
      rw [hpow_eq] at hpow; exact hg_eq ▸ hpow
  rw [injective_iff_map_eq_one]; intro γ hγ
  apply (map_eq_one_iff F hF_inj).mp
  refine GroupInverseSystem.Limit.ext fun k ↦ RightInn.ext_rInnSmul fun z ↦ ?_
  obtain ⟨y, rfl⟩ := hproj k z
  have hact_q : rProfiniteInnSmul (e.symm y) γ = e.symm y := by
    rw [← rAutSmul_profiniteInnToRightAut, hγ, rAutSmul_one]
  rw [rProfiniteInnSmul_eq_of_diagram D hsurj hproj e (e.symm y) γ, e.apply_symm_apply] at hact_q
  exact congrArg (fun w : D.Limit ↦ w k) (by simpa [F] using congrArg e hact_q)

end PadicThreeTakasaki

/-! ### 2. Sharpness Counterexample on `TakasakiProdThree := ℕ → Quandle.AddCore (ZMod 3)` -/

section TakasakiProductCounterexample

/-- Discrete `Quandle.AddCore (ZMod n)` is a profinite quandle for nonzero `n`. -/
instance instIsProfiniteQuandleAddCoreZMod (n : ℕ) [NeZero n] :
    IsProfiniteQuandle (Quandle.AddCore (ZMod n)) := by
  have _ : DiscreteTopology (Quandle.AddCore (ZMod n)) :=
    (addCoreHomeomorph (ZMod n)).symm.discreteTopology
  exact IsProfiniteQuandle.of_finite_discrete

/-- Countable product `ℕ → Quandle.AddCore (ZMod 3)` of 3-element Takasaki quandles. -/
abbrev TakasakiProdThree : Type := ℕ → Quandle.AddCore (ZMod 3)

/-- Basepoint `n ↦ ofVal 0` in `TakasakiProdThree`. -/
def takasakiProdZero : TakasakiProdThree := fun _ ↦ .ofVal 0
private def takasakiProdOnes : TakasakiProdThree := fun _ ↦ .ofVal 1

/-- `TakasakiProdThree` is infinite. -/
scoped instance instInfiniteTakasakiProdThree : Infinite TakasakiProdThree :=
  Infinite.of_injective
    (fun k n : ℕ ↦ Quandle.AddCore.ofVal (if n = k then (1 : ZMod 3) else 0)) fun i _ hij ↦ by
      by_contra hne; have hval := congrArg Quandle.AddCore.val (congrFun hij i); simp [hne] at hval

/-- `TakasakiProdThree` is a profinite quandle as an indexed product of finite discrete quandles. -/
theorem isProfiniteQuandle_takasakiProdThree : IsProfiniteQuandle TakasakiProdThree :=
  inferInstance

private lemma addCore_zmodThree_midpoint_act (u v : ZMod 3) : 2 • (2 * (u + v)) - u = v := by
  revert u v; decide

/-- `TakasakiProdThree` is algebraically connected (every pair is linked by a single symmetry). -/
theorem isAlgConnected_takasakiProdThree : IsAlgConnected TakasakiProdThree := by
  refine ⟨⟨takasakiProdZero⟩, fun x y ↦ ⟨symmInn (fun n ↦ .ofVal (2 * ((x n).val + (y n).val))),
    funext fun n ↦ Quandle.AddCore.ext ?_⟩⟩
  simp only [rInnSmul_symmInn, rAct_pi, rAct_addCore, Quandle.AddCore.val_ofVal]
  exact addCore_zmodThree_midpoint_act (x n).val (y n).val

/-- `TakasakiProdThree` is profinitely connected. -/
theorem isProfinitelyConnected_takasakiProdThree : IsProfinitelyConnected TakasakiProdThree :=
  isAlgConnected_takasakiProdThree.isProfinitelyConnected

/-- Submodule of `ℕ → ZMod 3` consisting of sequences that vanish eventually. -/
def eventuallyZeroZModThree : Submodule (ZMod 3) (ℕ → ZMod 3) where
  carrier := { f : ℕ → ZMod 3 | ∃ N : ℕ, ∀ n ≥ N, f n = 0 }
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
    simp [h₁ n ((le_max_left _ _).trans hn), h₂ n ((le_max_right _ _).trans hn)]⟩
  smul_mem' := fun c _ ⟨N, h⟩ ↦ ⟨N, fun n hn ↦ by simp [h n hn]⟩

private def onesZModThree : ℕ → ZMod 3 := fun _ ↦ 1
private lemma onesZModThree_notMem_eventuallyZero :
    onesZModThree ∉ eventuallyZeroZModThree := fun ⟨N, hN⟩ ↦ one_ne_zero (hN N le_rfl)

/-- Discontinuous `ZMod 3`-linear functional `(ℕ → ZMod 3) →ₗ[ZMod 3] ZMod 3` vanishing on
`eventuallyZeroZModThree` and sending the constant-`1` sequence to `1`. -/
noncomputable def tailLinearForm : (ℕ → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  (LinearMap.exists_extend_of_notMem (0 : eventuallyZeroZModThree →ₗ[ZMod 3] ZMod 3)
    onesZModThree_notMem_eventuallyZero (1 : ZMod 3)).choose

private lemma tailLinearForm_eq_zero_of_mem {f : ℕ → ZMod 3} (hf : f ∈ eventuallyZeroZModThree) :
    tailLinearForm f = 0 := by
  have h := (LinearMap.exists_extend_of_notMem (0 : eventuallyZeroZModThree →ₗ[ZMod 3] ZMod 3)
    onesZModThree_notMem_eventuallyZero (1 : ZMod 3)).choose_spec.1
  simpa [tailLinearForm] using DFunLike.congr_fun h ⟨f, hf⟩

private lemma tailLinearForm_ones : tailLinearForm onesZModThree = 1 :=
  (LinearMap.exists_extend_of_notMem (0 : eventuallyZeroZModThree →ₗ[ZMod 3] ZMod 3)
    onesZModThree_notMem_eventuallyZero (1 : ZMod 3)).choose_spec.2

private def permOfSignedAffine (ε : ZMod 3) (hε : ε * ε = 1) (c : ZMod 3) :
    Equiv.Perm (ZMod 3) where
  toFun z := ε * (z - c)
  invFun z := ε * z + c
  left_inv z := by linear_combination (z - c) * hε
  right_inv z := by linear_combination z * hε

private def takasakiTransVec (g : RightInn TakasakiProdThree) (n : ℕ) : ZMod 3 :=
  (rInnSmul takasakiProdZero g n).val
private def takasakiLinVal (g : RightInn TakasakiProdThree) : ZMod 3 :=
  (rInnSmul takasakiProdOnes g 0).val - takasakiTransVec g 0

private lemma rInnSmul_takasakiProdThree_eq (g : RightInn TakasakiProdThree) :
    takasakiLinVal g * takasakiLinVal g = 1 ∧
      ∀ (x : TakasakiProdThree) (n : ℕ),
        (rInnSmul x g n).val = takasakiLinVal g * (x n).val + takasakiTransVec g n := by
  suffices ∃ (ε : ZMod 3) (b : ℕ → ZMod 3), ε * ε = 1 ∧
      ∀ (x : TakasakiProdThree) (n : ℕ), (rInnSmul x g n).val = ε * (x n).val + b n by
    obtain ⟨ε, b, hsq, hg⟩ := this
    have hb : takasakiTransVec g = b := funext fun n ↦ by
      simpa [takasakiTransVec, takasakiProdZero] using hg takasakiProdZero n
    have hε : takasakiLinVal g = ε := by
      have h1 := hg takasakiProdOnes 0
      dsimp [takasakiLinVal, takasakiProdOnes] at h1 ⊢; rw [hb, h1]; ring
    rw [hε, hb]; exact ⟨hsq, hg⟩
  have hg : g ∈ Subgroup.closure
      (Set.range (symmInn : TakasakiProdThree → RightInn TakasakiProdThree)) := by
    rw [RightInn.closure_range_symmInn]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hv =>
    obtain ⟨y, rfl⟩ := hv; refine ⟨-1, fun n ↦ 2 • (y n).val, by ring, fun x n ↦ ?_⟩
    simp only [rInnSmul_symmInn, rAct_pi, rAct_addCore, Quandle.AddCore.val_ofVal]; ring
  | one => exact ⟨1, 0, by ring, fun x n ↦ by simp⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨ε₁, b₁, hsq₁, h₁⟩ := ih₁; obtain ⟨ε₂, b₂, hsq₂, h₂⟩ := ih₂
    refine ⟨ε₂ * ε₁, fun n ↦ ε₂ * b₁ n + b₂ n, by linear_combination ε₁ * ε₁ * hsq₂ + hsq₁,
      fun x n ↦ by rw [rInnSmul_mul, h₂, h₁]; ring⟩
  | inv g₀ _ ih =>
    obtain ⟨ε, b, hsq, h₀⟩ := ih; refine ⟨ε, fun n ↦ -ε * b n, hsq, fun y n ↦ ?_⟩
    let x' : TakasakiProdThree := fun k ↦ .ofVal (ε * (y k).val + -ε * b k)
    have hact : rInnSmul x' g₀ = y := funext fun k ↦ Quandle.AddCore.ext <| by
      rw [h₀]; dsimp [x']; linear_combination ((y k).val - b k) * hsq
    exact congrArg (fun q : TakasakiProdThree ↦ (q n).val)
      (by simpa [rInnSmul_inv_cancel] using congrArg (fun q ↦ rInnSmul q g₀⁻¹) hact |>.symm)

private noncomputable def takasakiTailPermHom :
    RightInn TakasakiProdThree →* Equiv.Perm (ZMod 3) where
  toFun g := permOfSignedAffine (takasakiLinVal g) (rInnSmul_takasakiProdThree_eq g).1
    (tailLinearForm (takasakiTransVec g))
  map_one' := by
    have hb : takasakiTransVec 1 = 0 := funext fun _ ↦ rfl
    have hε : takasakiLinVal 1 = 1 := by simp [takasakiLinVal, takasakiProdOnes, hb]
    ext z; change takasakiLinVal 1 * (z - tailLinearForm (takasakiTransVec 1)) = z
    rw [hε, hb, map_zero, sub_zero, one_mul]
  map_mul' g₁ g₂ := by
    have hb : takasakiTransVec (g₁ * g₂) =
        takasakiLinVal g₂ • takasakiTransVec g₁ + takasakiTransVec g₂ := funext fun n ↦ by
      change (rInnSmul (rInnSmul takasakiProdZero g₁) g₂ n).val = _
      rw [(rInnSmul_takasakiProdThree_eq g₂).2]; rfl
    have hε : takasakiLinVal (g₁ * g₂) = takasakiLinVal g₂ * takasakiLinVal g₁ := by
      change (rInnSmul (rInnSmul takasakiProdOnes g₁) g₂ 0).val -
        (rInnSmul (rInnSmul takasakiProdZero g₁) g₂ 0).val = _
      rw [(rInnSmul_takasakiProdThree_eq g₂).2, (rInnSmul_takasakiProdThree_eq g₂).2,
        (rInnSmul_takasakiProdThree_eq g₁).2]; dsimp [takasakiProdOnes, takasakiTransVec]; ring
    ext z
    change takasakiLinVal (g₁ * g₂) * (z - tailLinearForm (takasakiTransVec (g₁ * g₂))) =
      takasakiLinVal g₁ * (takasakiLinVal g₂ * (z - tailLinearForm (takasakiTransVec g₂)) -
        tailLinearForm (takasakiTransVec g₁))
    rw [hb, map_add, map_smul, smul_eq_mul, hε]
    linear_combination -takasakiLinVal g₁ * tailLinearForm (takasakiTransVec g₁) *
      (rInnSmul_takasakiProdThree_eq g₂).1

private local instance instTopSpacePermZModThree : TopologicalSpace (Equiv.Perm (ZMod 3)) := ⊥
private local instance instDiscretePermZModThree : DiscreteTopology (Equiv.Perm (ZMod 3)) := ⟨rfl⟩
private local instance instTopGroupPermZModThree : IsTopologicalGroup (Equiv.Perm (ZMod 3)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private noncomputable def profiniteTailPermHom :
    ProfiniteInn TakasakiProdThree →ₜ* Equiv.Perm (ZMod 3) :=
  (profiniteInnContinuousMonoidHomEquiv TakasakiProdThree (Equiv.Perm (ZMod 3))).symm
    takasakiTailPermHom

private lemma profiniteTailPermHom_linear_diff (γ : ProfiniteInn TakasakiProdThree) :
    profiniteTailPermHom γ 1 - profiniteTailPermHom γ 0 =
      (rProfiniteInnSmul takasakiProdOnes γ 0).val -
        (rProfiniteInnSmul takasakiProdZero γ 0).val := by
  have _ : DiscreteTopology (Quandle.AddCore (ZMod 3)) :=
    (addCoreHomeomorph (ZMod 3)).symm.discreteTopology
  have hcont₁ : Continuous (fun w : ProfiniteInn TakasakiProdThree ↦
      profiniteTailPermHom w 1 - profiniteTailPermHom w 0) :=
    (continuous_of_discreteTopology (f := fun σ : Equiv.Perm (ZMod 3) ↦ σ 1 - σ 0)).comp
      profiniteTailPermHom.continuous
  have hval_cont : ∀ q : TakasakiProdThree,
      Continuous (fun w : ProfiniteInn TakasakiProdThree ↦ (rProfiniteInnSmul q w 0).val) :=
    fun q ↦ (addCoreHomeomorph (ZMod 3)).continuous.comp
      ((continuous_apply 0).comp (continuous_rProfiniteInnSmul_right q))
  have hcont₂ : Continuous (fun w : ProfiniteInn TakasakiProdThree ↦
      (rProfiniteInnSmul takasakiProdOnes w 0).val -
        (rProfiniteInnSmul takasakiProdZero w 0).val) :=
    (hval_cont takasakiProdOnes).sub (hval_cont takasakiProdZero)
  exact congrFun ((denseRange_toProfiniteInn TakasakiProdThree).equalizer hcont₁ hcont₂
    (funext fun g ↦ by
      simp only [Function.comp_apply, profiniteTailPermHom,
        profiniteInnContinuousMonoidHomEquiv_symm_toProfiniteInn, rProfiniteInnSmul_toProfiniteInn]
      change takasakiLinVal g * (1 - tailLinearForm (takasakiTransVec g)) -
        takasakiLinVal g * (0 - tailLinearForm (takasakiTransVec g)) = takasakiLinVal g; ring)) γ

private def takasakiProdTrans (v : ℕ → ZMod 3) : RightInn TakasakiProdThree :=
  symmInn takasakiProdZero * symmInn (fun n ↦ .ofVal (2 * v n))

private lemma rInnSmul_takasakiProdTrans (v : ℕ → ZMod 3) (x : TakasakiProdThree) (n : ℕ) :
    (rInnSmul x (takasakiProdTrans v) n).val = (x n).val + v n := by
  have hv : ∀ a c : ZMod 3, 2 • (2 * c) - (2 • (0 : ZMod 3) - a) = a + c := by decide
  simp only [takasakiProdTrans, rInnSmul_mul, rInnSmul_symmInn, rAct_pi, rAct_addCore,
    takasakiProdZero, Quandle.AddCore.val_ofVal]; exact hv (x n).val (v n)

private lemma takasakiTailPermHom_trans (v : ℕ → ZMod 3) (z : ZMod 3) :
    takasakiTailPermHom (takasakiProdTrans v) z = z - tailLinearForm v := by
  have hb : takasakiTransVec (takasakiProdTrans v) = v := funext fun n ↦ by
    simpa [takasakiTransVec, takasakiProdZero] using rInnSmul_takasakiProdTrans v takasakiProdZero n
  have hε : takasakiLinVal (takasakiProdTrans v) = 1 := by
    have h1 := rInnSmul_takasakiProdTrans v takasakiProdOnes 0
    dsimp [takasakiLinVal, takasakiProdOnes] at h1 ⊢; rw [hb, h1]; ring
  change takasakiLinVal (takasakiProdTrans v) *
    (z - tailLinearForm (takasakiTransVec (takasakiProdTrans v))) = z - tailLinearForm v
  rw [hε, hb, one_mul]

private def prefixIndicatorZModThree (N : ℕ) : ℕ → ZMod 3 := fun n ↦ if n < N then 1 else 0
private lemma prefixIndicator_mem_eventuallyZero (N : ℕ) :
    prefixIndicatorZModThree N ∈ eventuallyZeroZModThree :=
  ⟨N, fun n hn ↦ by simp [prefixIndicatorZModThree, not_lt.mpr hn]⟩

private lemma eq_of_clusterPt_eventually_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [DiscreteTopology Y] {seq : ℕ → X} {x₀ : X}
    (hcl : ClusterPt x₀ (Filter.map seq Filter.atTop)) {f : X → Y} (hf : Continuous f) {y₀ : Y}
    (hev : ∃ N₀ : ℕ, ∀ N ≥ N₀, f (seq N) = y₀) : f x₀ = y₀ := by
  obtain ⟨N₀, hN₀⟩ := hev
  have _ : (nhds x₀ ⊓ Filter.map seq Filter.atTop).NeBot := hcl.neBot
  have hU : f ⁻¹' {f x₀} ∈ nhds x₀ := (hf.isOpen_preimage _ (isOpen_discrete _)).mem_nhds rfl
  have hF : { x : X | f x = y₀ } ∈ Filter.map seq Filter.atTop :=
    Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩)
  obtain ⟨x, hx₁, hx₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem_inf hU hF)
  exact hx₁.symm.trans hx₂

/-- There exists a nontrivial `k : ProfiniteInn TakasakiProdThree` acting as the identity on
`TakasakiProdThree` that fails to commute with every `s` acting as `x ↦ rAct x takasakiProdZero`. -/
theorem exists_nontrivial_act_id_noncomm_takasakiProdThree :
    ∃ k : ProfiniteInn TakasakiProdThree,
      (∀ x : TakasakiProdThree, rProfiniteInnSmul x k = x) ∧ k ≠ 1 ∧
      ∀ s : ProfiniteInn TakasakiProdThree,
        (∀ x : TakasakiProdThree, rProfiniteInnSmul x s = rAct x takasakiProdZero) →
        k * s ≠ s * k := by
  let seq : ℕ → ProfiniteInn TakasakiProdThree :=
    fun N ↦ toProfiniteInn (takasakiProdTrans (prefixIndicatorZModThree N))
  have _ : CompactSpace (ProfiniteInn TakasakiProdThree) := IsProfiniteGroup.compactSpace
  obtain ⟨gInf, hcl⟩ := exists_clusterPt_of_compactSpace (Filter.map seq Filter.atTop)
  have hPhi_gInf : profiniteTailPermHom gInf = 1 := by
    refine eq_of_clusterPt_eventually_eq (f := ⇑profiniteTailPermHom) hcl
      profiniteTailPermHom.continuous ⟨0, fun N _ ↦ ?_⟩
    change profiniteTailPermHom
      (toProfiniteInn (takasakiProdTrans (prefixIndicatorZModThree N))) = 1
    rw [profiniteTailPermHom, profiniteInnContinuousMonoidHomEquiv_symm_toProfiniteInn]; ext z
    rw [takasakiTailPermHom_trans, tailLinearForm_eq_zero_of_mem
      (prefixIndicator_mem_eventuallyZero N), sub_zero, Equiv.Perm.one_apply]
  have _ : DiscreteTopology (Quandle.AddCore (ZMod 3)) :=
    (addCoreHomeomorph (ZMod 3)).symm.discreteTopology
  have hact_gInf : ∀ x : TakasakiProdThree,
      rProfiniteInnSmul x gInf = rInnSmul x (takasakiProdTrans onesZModThree) := fun x ↦ funext
    fun n ↦ by
      refine eq_of_clusterPt_eventually_eq hcl
        ((continuous_apply n).comp (continuous_rProfiniteInnSmul_right x)) ⟨n + 1, fun N hN ↦ ?_⟩
      refine Quandle.AddCore.ext ?_
      simp only [Function.comp_apply, seq, rProfiniteInnSmul_toProfiniteInn,
        rInnSmul_takasakiProdTrans, prefixIndicatorZModThree, onesZModThree,
        show n < N by omega, ↓reduceIte]
  let k : ProfiniteInn TakasakiProdThree :=
    gInf⁻¹ * toProfiniteInn (takasakiProdTrans onesZModThree)
  have hk_act : ∀ x : TakasakiProdThree, rProfiniteInnSmul x k = x := fun x ↦ by
    rw [show k = gInf⁻¹ * toProfiniteInn (takasakiProdTrans onesZModThree) from rfl,
      rProfiniteInnSmul_mul, rProfiniteInnSmul_toProfiniteInn, ← hact_gInf,
      rProfiniteInnSmul_inv_cancel']
  have hPhi_k : ∀ z : ZMod 3, profiniteTailPermHom k z = z - 1 := fun z ↦ by
    have hmul : profiniteTailPermHom k =
        takasakiTailPermHom (takasakiProdTrans onesZModThree) := by
      rw [show k = gInf⁻¹ * toProfiniteInn (takasakiProdTrans onesZModThree) from rfl,
        map_mul, map_inv, hPhi_gInf, inv_one, one_mul, profiniteTailPermHom,
        profiniteInnContinuousMonoidHomEquiv_symm_toProfiniteInn]
    rw [hmul, takasakiTailPermHom_trans, tailLinearForm_ones]
  have hk_ne : k ≠ 1 := fun hk1 ↦ by
    have h0 := hPhi_k 0; rw [hk1, map_one, Equiv.Perm.one_apply] at h0; exact absurd h0 (by decide)
  refine ⟨k, hk_act, hk_ne, fun s hs hcomm ↦ ?_⟩
  have hs_diff : profiniteTailPermHom s 1 - profiniteTailPermHom s 0 = -1 := by
    rw [profiniteTailPermHom_linear_diff, hs takasakiProdOnes, hs takasakiProdZero]; decide
  have hperm_comm : profiniteTailPermHom k * profiniteTailPermHom s =
      profiniteTailPermHom s * profiniteTailPermHom k := by rw [← map_mul, ← map_mul, hcomm]
  have heval := Equiv.Perm.ext_iff.mp hperm_comm 1
  simp only [Equiv.Perm.mul_apply, hPhi_k, sub_self] at heval
  have h1 : profiniteTailPermHom s 1 - profiniteTailPermHom s 0 = 1 := by linear_combination heval
  exact absurd (h1.symm.trans hs_diff) (by decide)

/-- The action homomorphism `profiniteInnToRightAut TakasakiProdThree` is not injective. -/
theorem not_injective_profiniteInnToRightAut_takasakiProdThree :
    ¬ Function.Injective (profiniteInnToRightAut TakasakiProdThree) := fun hinj ↦ by
  obtain ⟨k, hk_act, hk_ne, _⟩ := exists_nontrivial_act_id_noncomm_takasakiProdThree
  exact hk_ne <| (map_eq_one_iff _ hinj).mp <| MulOpposite.unop_injective <| ShelfEquiv.ext hk_act

/-- On the profinitely connected profinite quandle `TakasakiProdThree`, the basepoint symmetry
`profiniteSymmInn takasakiProdZero` is not central in `profiniteInnStabilizer takasakiProdZero`. -/
theorem not_isCentralInSubgroup_profiniteSymmInn_takasakiProdThree :
    ¬ IsCentralInSubgroup (profiniteInnStabilizer takasakiProdZero)
        (profiniteSymmInn takasakiProdZero) :=
  fun hcent ↦ by
    obtain ⟨k, hk_act, _, hnoncomm⟩ := exists_nontrivial_act_id_noncomm_takasakiProdThree
    exact hnoncomm (profiniteSymmInn takasakiProdZero)
      (fun x ↦ rProfiniteInnSmul_profiniteSymmInn x takasakiProdZero)
      (hcent.comm k (hk_act takasakiProdZero))

end TakasakiProductCounterexample

/-! ### 3. Sharpness Counterexample on `Multiplicative ℤ_[2]` (`PadicTwoCosetQuandle`) -/

section PadicTwoCosetCounterexample
/-- Multiplicative `2`-adic integer group `Multiplicative ℤ_[2]`. -/
abbrev PadicTwoMulGroup : Type := Multiplicative ℤ_[2]
/-- Distinguished element `Multiplicative.ofAdd 1` in `PadicTwoMulGroup`. -/
noncomputable def padicTwoGen : PadicTwoMulGroup := Multiplicative.ofAdd (1 : ℤ_[2])
/-- Cyclic subgroup `Subgroup.zpowers padicTwoGen` (`ℤ` inside `Multiplicative ℤ_[2]`). -/
noncomputable def padicTwoIntSubgroup : Subgroup PadicTwoMulGroup := Subgroup.zpowers padicTwoGen
/-- `PadicTwoMulGroup` is a profinite group. -/
instance instIsProfiniteGroupPadicTwoMulGroup : IsProfiniteGroup PadicTwoMulGroup :=
  (isProfiniteAddGroup_iff_multiplicative ℤ_[2]).mp inferInstance
/-- `padicTwoGen` lies in the center of `padicTwoIntSubgroup`. -/
instance instIsCentralInSubgroupPadicTwoGen :
    IsCentralInSubgroup padicTwoIntSubgroup padicTwoGen :=
  ⟨Subgroup.mem_zpowers padicTwoGen, fun k _ ↦ mul_comm k padicTwoGen⟩
/-- Right coset quandle `RightCosetQuandle padicTwoIntSubgroup padicTwoGen` on `ℤ \ ℤ_[2]`. -/
abbrev PadicTwoCosetQuandle : Type := RightCosetQuandle padicTwoIntSubgroup padicTwoGen
private lemma mem_padicTwoIntSubgroup_iff (x : ℤ_[2]) :
    Multiplicative.ofAdd x ∈ padicTwoIntSubgroup ↔ ∃ n : ℤ, (n : ℤ_[2]) = x := by
  rw [padicTwoIntSubgroup, Subgroup.mem_zpowers_iff]; refine exists_congr fun n ↦ ?_
  rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_zpow, padicTwoGen, toAdd_ofAdd, toAdd_ofAdd,
    zsmul_one]
private noncomputable def padicTwoThreeUnit : ℤ_[2]ˣ :=
  (isUnit_natCast_padicInt_of_not_dvd (p := 2) (m := 3) (by omega)).unit
private noncomputable def padicTwoInvThree : ℤ_[2] := ((padicTwoThreeUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
private lemma three_mul_padicTwoInvThree : (3 : ℤ_[2]) * padicTwoInvThree = 1 := by
  have h := Units.mul_inv padicTwoThreeUnit
  change (((3 : ℕ) : ℤ_[2]) * padicTwoInvThree) = 1 at h; simpa using h
private lemma ofAdd_invThree_notMem_padicTwoIntSubgroup :
    Multiplicative.ofAdd padicTwoInvThree ∉ padicTwoIntSubgroup := by
  rw [mem_padicTwoIntSubgroup_iff]; rintro ⟨n, hn⟩
  have hmul : ((3 * n : ℤ) : ℤ_[2]) = ((1 : ℤ) : ℤ_[2]) := by
    push_cast; rw [hn, three_mul_padicTwoInvThree]
  have heq := (PadicInt.intCast_eq (3 * n) 1).mp hmul; omega
/-- `padicTwoIntSubgroup` is a proper subgroup of `PadicTwoMulGroup` (`H ≠ ⊤`). -/
theorem padicTwoIntSubgroup_ne_top : padicTwoIntSubgroup ≠ ⊤ :=
  fun htop ↦ ofAdd_invThree_notMem_padicTwoIntSubgroup (htop ▸ Subgroup.mem_top _)
/-- `padicTwoIntSubgroup` is dense in `PadicTwoMulGroup`. -/
theorem dense_padicTwoIntSubgroup : Dense (padicTwoIntSubgroup : Set PadicTwoMulGroup) := by
  have h_eq : (padicTwoIntSubgroup : Set PadicTwoMulGroup) =
      Homeomorph.ofAdd '' Set.range (Int.cast : ℤ → ℤ_[2]) := by
    ext g; refine ⟨fun hg ↦ ?_, ?_⟩
    · obtain ⟨n, hn⟩ := (mem_padicTwoIntSubgroup_iff g.toAdd).mp (by simpa using hg)
      exact ⟨(n : ℤ_[2]), ⟨n, rfl⟩, by rw [hn]; rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact (mem_padicTwoIntSubgroup_iff (n : ℤ_[2])).mpr ⟨n, rfl⟩
  rw [dense_iff_closure_eq, h_eq, ← Homeomorph.image_closure Homeomorph.ofAdd,
    (PadicInt.denseRange_intCast (p := 2)).closure_eq, Set.image_univ,
    Homeomorph.ofAdd.surjective.range_eq]
/-- System of right coset representatives of `padicTwoIntSubgroup` in `PadicTwoMulGroup`. -/
noncomputable def padicTwoCosetRep :
    Quotient (QuotientGroup.rightRel padicTwoIntSubgroup) → PadicTwoMulGroup := Quotient.out
/-- `padicTwoCosetRep` bijects onto the right cosets of `padicTwoIntSubgroup`. -/
theorem bijective_mk_padicTwoCosetRep :
    Function.Bijective (fun c ↦
      Quotient.mk (QuotientGroup.rightRel padicTwoIntSubgroup) (padicTwoCosetRep c)) :=
  ⟨fun c₁ c₂ h ↦ by
      have h1 : Quotient.mk _ (Quotient.out c₁) = Quotient.mk _ (Quotient.out c₂) := h
      rwa [Quotient.out_eq, Quotient.out_eq] at h1, fun c ↦ ⟨c, Quotient.out_eq c⟩⟩
/-- Right-coset conjugates of `padicTwoGen` topologically generate `PadicTwoMulGroup`. -/
theorem topologicallyGenerates_padicTwoCosetConj :
    TopologicallyGenerates
      (Set.range fun c ↦ (padicTwoCosetRep c)⁻¹ * padicTwoGen * padicTwoCosetRep c) := by
  have hconj : ∀ g : PadicTwoMulGroup, g⁻¹ * padicTwoGen * g = padicTwoGen := fun g ↦ by
    calc g⁻¹ * padicTwoGen * g = padicTwoGen * (g⁻¹ * g) := by simp [mul_comm]
      _ = padicTwoGen := by simp
  have hrange : (Set.range fun c ↦ (padicTwoCosetRep c)⁻¹ * padicTwoGen * padicTwoCosetRep c) =
      {padicTwoGen} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff, hconj]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨Quotient.mk _ 1, hx.symm⟩⟩
  rw [topologicallyGenerates_iff_dense, hrange, ← Subgroup.zpowers_eq_closure]
  exact dense_padicTwoIntSubgroup
private lemma not_isClosed_padicTwoIntSubgroup :
    ¬ IsClosed (padicTwoIntSubgroup : Set PadicTwoMulGroup) := fun hcl ↦
  padicTwoIntSubgroup_ne_top <| SetLike.coe_injective <| by
    rw [← hcl.closure_eq, dense_padicTwoIntSubgroup.closure_eq, Subgroup.coe_top]
/-- Under the quotient topology, `PadicTwoCosetQuandle` is not Hausdorff (`¬ T2Space`). -/
theorem not_t2Space_padicTwoCosetQuandle : ¬ T2Space PadicTwoCosetQuandle := fun _ ↦ by
  apply not_isClosed_padicTwoIntSubgroup
  have hpre : RightCosetQuandle.mk padicTwoIntSubgroup padicTwoGen ⁻¹'
      {RightCosetQuandle.mk padicTwoIntSubgroup padicTwoGen 1} =
      (padicTwoIntSubgroup : Set PadicTwoMulGroup) := by
    ext g; simp [RightCosetQuandle.mk_eq_mk_iff]
  rw [← hpre]; exact isClosed_singleton.preimage RightCosetQuandle.isQuotientMap_mk.continuous
/-- Under the quotient topology, `PadicTwoCosetQuandle` is not a profinite quandle. -/
theorem not_isProfiniteQuandle_padicTwoCosetQuandle : ¬ IsProfiniteQuandle PadicTwoCosetQuandle :=
  fun _ ↦ not_t2Space_padicTwoCosetQuandle IsProfiniteQuandle.t2Space
/-- `PadicTwoCosetQuandle` has at least two distinct elements. -/
theorem nontrivial_padicTwoCosetQuandle : Nontrivial PadicTwoCosetQuandle := by
  refine ⟨RightCosetQuandle.mk _ _ 1,
    RightCosetQuandle.mk _ _ (Multiplicative.ofAdd padicTwoInvThree), fun h ↦ ?_⟩
  rw [RightCosetQuandle.mk_eq_mk_iff, inv_one, mul_one] at h
  exact ofAdd_invThree_notMem_padicTwoIntSubgroup h
/-- The quandle operation on `PadicTwoCosetQuandle` is trivial (`Shelf.IsTrivial`). -/
theorem isTrivial_padicTwoCosetQuandle : Shelf.IsTrivial PadicTwoCosetQuandle := by
  intro y x; induction x using RightCosetQuandle.ind with
  | hmk g => induction y using RightCosetQuandle.ind with
    | hmk k =>
      change rAct (RightCosetQuandle.mk _ _ g) (RightCosetQuandle.mk _ _ k) =
        RightCosetQuandle.mk _ _ g
      rw [RightCosetQuandle.rAct_mk, RightCosetQuandle.mk_eq_mk_iff]
      have hcomm : g * k⁻¹ * padicTwoGen * k = g * padicTwoGen := by
        calc g * k⁻¹ * padicTwoGen * k = g * padicTwoGen * (k⁻¹ * k) := by
              simp only [mul_assoc, mul_comm, mul_left_comm]
          _ = g * padicTwoGen := by simp
      rw [hcomm, mul_inv_rev, mul_comm padicTwoGen⁻¹ g⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
      exact inv_mem (Subgroup.mem_zpowers padicTwoGen)
private lemma subsingleton_rightInn_of_isTrivial {Q : Type*} [Quandle Q] (hQ : Shelf.IsTrivial Q) :
    Subsingleton (RightInn Q) := by
  refine ⟨fun g₁ g₂ ↦ ?_⟩; suffices ∀ g : RightInn Q, g = 1 by rw [this g₁, this g₂]
  intro g
  have hg : g ∈ Subgroup.closure (Set.range (symmInn : Q → RightInn Q)) := by
    rw [RightInn.closure_range_symmInn]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hv => obtain ⟨y, rfl⟩ := hv; exact RightInn.ext_rInnSmul fun x ↦ hQ y x
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, one_mul]
  | inv _ _ ih => rw [ih, inv_one]
/-- `ProfiniteInn PadicTwoCosetQuandle` is the trivial group (`Subsingleton`). -/
theorem subsingleton_profiniteInn_padicTwoCosetQuandle :
    Subsingleton (ProfiniteInn PadicTwoCosetQuandle) := by
  have _ : Subsingleton (RightInn PadicTwoCosetQuandle) :=
    subsingleton_rightInn_of_isTrivial isTrivial_padicTwoCosetQuandle
  exact ((TauCeti.ProfiniteCompletion.etaFn_bijective_of_finite
    (RightInn PadicTwoCosetQuandle)).2).subsingleton
/-- No topology on `PadicTwoCosetQuandle` makes it a profinitely connected profinite quandle. -/
theorem not_exists_profiniteTopology_isProfinitelyConnected_padicTwoCosetQuandle :
    ¬ ∃ (τ : TopologicalSpace PadicTwoCosetQuandle)
        (hprof : @IsProfiniteQuandle PadicTwoCosetQuandle _ τ),
        @IsProfinitelyConnected PadicTwoCosetQuandle _ τ hprof := by
  rintro ⟨τ, hprof, _, hconn⟩
  have _ : Subsingleton (ProfiniteInn PadicTwoCosetQuandle) :=
    subsingleton_profiniteInn_padicTwoCosetQuandle
  obtain ⟨x, y, hne⟩ := nontrivial_padicTwoCosetQuandle
  obtain ⟨g, hg⟩ := hconn x y
  rw [Subsingleton.elim g 1, @rProfiniteInnSmul_one PadicTwoCosetQuandle _ τ hprof x] at hg
  exact hne hg
end PadicTwoCosetCounterexample

/-! ### 4. End-to-End Coset Instantiation on `Quandle.AddCore ℤ_[3]` -/

section PadicThreeConnectedInstantiation

/-- Distinguished basepoint `0` in `Quandle.AddCore ℤ_[3]`. -/
noncomputable def padicThreeZero : Quandle.AddCore ℤ_[3] := .ofVal 0

/-- The stabilizer of `0` in `ProfiniteInn (Quandle.AddCore ℤ_[3])` is a proper closed subgroup. -/
theorem padicThreeZeroStabilizer_ne_top :
    profiniteInnStabilizer padicThreeZero ≠ ⊤ :=
  profiniteInnStabilizer_ne_top_of_nontrivial isProfinitelyConnected_addCore_padicThree
    padicThreeZero

/-- Instantiation of the faithful-action coset characterization on the infinite profinite quandle
`Quandle.AddCore ℤ_[3]` at basepoint `0`. -/
theorem padicThreeConnected_characterization :
    let H := profiniteInnStabilizer padicThreeZero
    let h := profiniteSymmInn padicThreeZero
    let g : { c : Quotient (QuotientGroup.rightRel H) // c ≠ Quotient.mk _ 1 } →
        ProfiniteInn (Quandle.AddCore ℤ_[3]) := fun c ↦ Quotient.out c.1
    IsCentralInSubgroup H h ∧
      (∀ c, profiniteSymmInn (rProfiniteInnSmul padicThreeZero (g c)) = (g c)⁻¹ * h * g c) ∧
      TopologicallyGenerates ({h} ∪ Set.range (fun c ↦ (g c)⁻¹ * h * g c)) := by
  refine profiniteConnected_characterization_of_injective
    isProfinitelyConnected_addCore_padicThree
    injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero _ fun x hx ↦ ?_
  have hne : Quotient.mk (QuotientGroup.rightRel (profiniteInnStabilizer padicThreeZero)) x ≠
      Quotient.mk _ 1 := fun heq ↦ hx <| by
    have hr : (QuotientGroup.rightRel (profiniteInnStabilizer padicThreeZero)).r x 1 :=
      Quotient.exact heq
    rw [QuotientGroup.rightRel_apply, one_mul, inv_mem_iff] at hr
    exact hr
  exact ⟨⟨Quotient.mk _ x, hne⟩, Quotient.exact (Quotient.out_eq (Quotient.mk _ x)).symm⟩

/-- Topological quandle isomorphism between the profinite right coset quandle at `0` and
`Quandle.AddCore ℤ_[3]`. -/
noncomputable def padicThreeRightCosetTopQuandleEquiv :
    @TopQuandleEquiv
      (RightCosetQuandle (profiniteInnStabilizer padicThreeZero)
        (profiniteSymmInn padicThreeZero))
      (Quandle.AddCore ℤ_[3])
      (@RightCosetQuandle.instQuandle _ _ _ _
        (isCentralInSubgroup_profiniteSymmInn_of_injective
          injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero))
      inferInstance inferInstance inferInstance :=
  profiniteRightCosetTopQuandleEquiv isProfinitelyConnected_addCore_padicThree
    injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero

/-- Instantiation of the closed-subgroup right-coset reconstruction theorem on the infinite
profinite group `ProfiniteInn (Quandle.AddCore ℤ_[3])` and its proper closed stabilizer subgroup. -/
theorem padicThreeRightCoset_isProfiniteAndConnected :
    let H := profiniteInnStabilizer padicThreeZero
    let h := profiniteSymmInn padicThreeZero
    @IsProfiniteQuandle (RightCosetQuandle H h)
      (@RightCosetQuandle.instQuandle _ _ _ _
        (isCentralInSubgroup_profiniteSymmInn_of_injective
          injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero))
      inferInstance ∧
    @IsProfinitelyConnected (RightCosetQuandle H h)
      (@RightCosetQuandle.instQuandle _ _ _ _
        (isCentralInSubgroup_profiniteSymmInn_of_injective
          injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero))
      inferInstance
      (@RightCosetQuandle.isProfiniteQuandle_of_isClosed _ _ _ _ H
        (isClosed_profiniteInnStabilizer padicThreeZero) h
        (isCentralInSubgroup_profiniteSymmInn_of_injective
          injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero)) := by
  let H := profiniteInnStabilizer padicThreeZero
  let h := profiniteSymmInn padicThreeZero
  let _ : IsCentralInSubgroup H h :=
    isCentralInSubgroup_profiniteSymmInn_of_injective
      injective_profiniteInnToRightAut_addCore_padicThree padicThreeZero
  have hgen : TopologicallyGenerates (Set.range fun x : ProfiniteInn (Quandle.AddCore ℤ_[3]) ↦
      x⁻¹ * h * x) := by
    refine padicThreeConnected_characterization.2.2.mono ?_
    rintro _ (rfl | ⟨c, rfl⟩)
    · exact ⟨1, by simp [h]⟩
    · exact ⟨Quotient.out c.1, rfl⟩
  exact RightCosetQuandle.isProfinitelyConnected_of_topologicallyGenerates H
    (isClosed_profiniteInnStabilizer padicThreeZero) h id hgen

end PadicThreeConnectedInstantiation
end Papers.arxiv_2406_15387
