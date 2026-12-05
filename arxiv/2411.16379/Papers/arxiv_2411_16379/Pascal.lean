module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.Defs

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Pascal Matrices, $pW \cong W/pW$, and Mod-$p^2$ Block Matrix Identities

Formalization of $pW \cong W/pW$ for free $(\mathbb{Z}/p^2\mathbb{Z})G$-modules, the
basis-quotient equivalence for $W/pW$, nilpotency and subdiagonal entries of $a_0 = a - I$
(with a sharp repair to `pasc2`), and mod-$p^2$ matrix/block-matrix identities.

## Main declarations

- `PTimesSubmoduleFp`, `pTimesFpEquiv`, `pTimesFpRep`, `pTimesSubmodule_isoRep_quotientPrimeRep`:
  $pW$ and $W / pW \cong pW$.
- `quotientModPLinearEquiv`, `QuotientModP.finrank_of_basis`:
  $W / pW \simeq_{\mathbb{F}_p} (\iota \to \mathbb{F}_p)$ from a $(\mathbb{Z}/p^s\mathbb{Z})$-basis.
- `pascalSubOne`, `pascal_pasc1`, `pascal_pasc2_counterexample`, `pascal_pasc2_sharp`,
  `pascal_pasc3`: power entries of $a_0 = a - I$ and repair to `pasc2`.
- `IsPMultipleMatrix`, `one_add_add_pow_prime_mod_sq`, `commutator_conj_mod_sq`,
  `exists_conj_one_add_pMultiple_eq`, `blockEntry`, `blockKron`, `blockDiagMat`: mod-$p^2$ and
  block-matrix identities.

## Source correspondence & errata

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), `\label{Pascal}`
  (lines 252–305), and Section 4 (lines 345–365).
- In `\label{pasc2}` (line 290), $(a_0^{\ell-1})_{j,2} = 0$ is stated for $j \le \ell + 1$
  (1-indexed), failing at $j = \ell + 1$ (`n = 3, \ell = 1`). The sharp bound is $j < \ell + 1$.
-/

public section

namespace Papers.arxiv_2411_16379

section PTimesModule

private lemma p_smul_mem_pTimesSubmodule_eq_zero (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] {y : W} (hy : y ∈ pTimesSubmodule p (R := ZMod (p ^ 2)) (W := W)) :
    (p : ZMod (p ^ 2)) • y = 0 := by
  rw [mem_pTimesSubmodule_iff] at hy; rcases hy with ⟨x, rfl⟩
  rw [smul_smul, ← Nat.cast_mul, ← pow_two p, ZMod.natCast_self, zero_smul]

private lemma p_dvd_val_of_p_mul_eq_zero (p : ℕ) [Fact p.Prime] {c : ZMod (p ^ 2)}
    (hc : (p : ZMod (p ^ 2)) * c = 0) : p ∣ c.val := by
  have hp0 : 0 < p := Nat.Prime.pos Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp0.ne'⟩
  refine (Nat.mul_dvd_mul_iff_left hp0).mp (by
    rw [← pow_two p, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hc])

private lemma p_mul_eq_zero_iff_exists_p_mul (p : ℕ) [Fact p.Prime] (c : ZMod (p ^ 2)) :
    (p : ZMod (p ^ 2)) * c = 0 ↔ ∃ d : ZMod (p ^ 2), c = (p : ZMod (p ^ 2)) * d := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Nat.Prime.pos Fact.out).ne'⟩
  refine ⟨fun hc ↦ ⟨((c.val / p : ℕ) : ZMod (p ^ 2)), ?_⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [← Nat.cast_mul, Nat.mul_div_cancel' (p_dvd_val_of_p_mul_eq_zero p hc)]
    exact (ZMod.natCast_zmod_val c).symm
  · rw [hd, ← mul_assoc, ← Nat.cast_mul, ← pow_two p, ZMod.natCast_self, zero_mul]

private lemma p_smul_eq_zero_iff_mem_pTimesSubmodule (p : ℕ) [Fact p.Prime] {W : Type*}
    [AddCommGroup W] [Module (ZMod (p ^ 2)) W] [Module.Free (ZMod (p ^ 2)) W] (w : W) :
    (p : ZMod (p ^ 2)) • w = 0 ↔ w ∈ pTimesSubmodule p (R := ZMod (p ^ 2)) (W := W) := by
  refine ⟨fun hw ↦ ?_, p_smul_mem_pTimesSubmodule_eq_zero p⟩
  let b := Module.Free.chooseBasis (ZMod (p ^ 2)) W
  let d := (b.repr w).mapRange (fun c ↦ ((c.val / p : ℕ) : ZMod (p ^ 2))) (by simp)
  rw [mem_pTimesSubmodule_iff]; refine ⟨b.repr.symm d, b.repr.injective ?_⟩; ext i
  simp only [map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul, d,
    Finsupp.mapRange_apply]
  have hpi : (p : ZMod (p ^ 2)) * b.repr w i = 0 := by
    simpa using DFunLike.congr_fun (congrArg b.repr hw) i
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Nat.Prime.pos Fact.out).ne'⟩
  rw [← Nat.cast_mul, Nat.mul_div_cancel' (p_dvd_val_of_p_mul_eq_zero p hpi), ZMod.natCast_zmod_val]

/-- The submodule $pW \le W$ of a $(\mathbb{Z}/p^2\mathbb{Z})$-module $W$, wrapped as a
diamond-free $\mathbb{Z}/p\mathbb{Z}$-module carrier. -/
@[ext]
structure PTimesSubmoduleFp (p : ℕ) (W : Type*) [AddCommGroup W] [Module (ZMod (p ^ 2)) W] where
  ofSubmodule ::
  /-- The underlying element in the submodule $pW$. -/
  toSubmodule : pTimesSubmodule p (R := ZMod (p ^ 2)) (W := W)

/-- Construct an element of `PTimesSubmoduleFp p W` from `(p : ZMod (p ^ 2)) • w`. -/
def PTimesSubmoduleFp.mk (p : ℕ) {W : Type*} [AddCommGroup W] [Module (ZMod (p ^ 2)) W] (w : W) :
    PTimesSubmoduleFp p W :=
  ⟨⟨(p : ZMod (p ^ 2)) • w, (mem_pTimesSubmodule_iff p _).mpr ⟨w, rfl⟩⟩⟩

@[simp] theorem PTimesSubmoduleFp.toSubmodule_mk (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] (w : W) :
    (PTimesSubmoduleFp.mk p w).toSubmodule.1 = (p : ZMod (p ^ 2)) • w := by
  simp [PTimesSubmoduleFp.mk]

instance instAddCommGroupPTimesSubmoduleFp (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] : AddCommGroup (PTimesSubmoduleFp p W) where
  add x y := ⟨x.toSubmodule + y.toSubmodule⟩; add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero := ⟨0⟩; zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  nsmul n x := ⟨n • x.toSubmodule⟩; nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  neg x := ⟨-x.toSubmodule⟩; sub x y := ⟨x.toSubmodule - y.toSubmodule⟩
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toSubmodule⟩; zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' n x := by
    ext1; change ((n + 1 : ℕ) : ℤ) • x.toSubmodule = (n : ℤ) • x.toSubmodule + x.toSubmodule
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext1; change Int.negSucc n • x.toSubmodule = -(((n.succ : ℕ) : ℤ) • x.toSubmodule)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _

/-- Scalar action of $\mathbb{Z}/p\mathbb{Z}$ on $pW$ via `(a.val : ZMod (p ^ 2)) • x`. -/
instance instSMulZModPTimesSubmoduleFp (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] : SMul (ZMod p) (PTimesSubmoduleFp p W) where
  smul a x := ⟨(a.val : ZMod (p ^ 2)) • x.toSubmodule⟩

@[simp] theorem PTimesSubmoduleFp.toSubmodule_zero (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] : (0 : PTimesSubmoduleFp p W).toSubmodule = 0 := rfl
@[simp] theorem PTimesSubmoduleFp.toSubmodule_add (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] (x y : PTimesSubmoduleFp p W) :
    (x + y).toSubmodule = x.toSubmodule + y.toSubmodule := rfl
@[simp] theorem PTimesSubmoduleFp.toSubmodule_smul (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] (a : ZMod p) (x : PTimesSubmoduleFp p W) :
    (a • x).toSubmodule = (a.val : ZMod (p ^ 2)) • x.toSubmodule := rfl

private lemma p_mul_natCast_smul_eq_zero (p k : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] {y : W} (hy : y ∈ pTimesSubmodule p (R := ZMod (p ^ 2)) (W := W)) :
    ((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2))) • y = 0 := by
  rw [mul_comm, mul_smul, p_smul_mem_pTimesSubmodule_eq_zero p hy, smul_zero]

/-- Canonical $\mathbb{Z}/p\mathbb{Z}$-module structure on $pW$ when $p$ is prime. -/
instance instModuleZModPTimesSubmoduleFp (p : ℕ) [Fact p.Prime] {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] : Module (ZMod p) (PTimesSubmoduleFp p W) where
  one_smul x := by ext1; have : Fact (1 < p) := ⟨Nat.Prime.one_lt Fact.out⟩; simp [ZMod.val_one]
  mul_smul a b x := by
    ext1; ext1; simp only [PTimesSubmoduleFp.toSubmodule_smul, SetLike.val_smul, smul_smul]
    have h : ((a * b).val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) *
        ((a.val * b.val / p : ℕ) : ZMod (p ^ 2)) = (a.val : ZMod (p ^ 2)) * b.val := by
      rw [ZMod.val_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_mul]
    rw [eq_sub_of_add_eq h, sub_smul, p_mul_natCast_smul_eq_zero p _ x.toSubmodule.2, sub_zero]
  smul_zero _ := by ext1; simp
  smul_add _ _ _ := by ext1; simp [smul_add]
  add_smul a b x := by
    ext1; ext1; simp only [PTimesSubmoduleFp.toSubmodule_smul, PTimesSubmoduleFp.toSubmodule_add,
      Submodule.coe_add, SetLike.val_smul]
    have h : ((a + b).val : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) *
        (((a.val + b.val) / p : ℕ) : ZMod (p ^ 2)) = (a.val : ZMod (p ^ 2)) + b.val := by
      rw [ZMod.val_add, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_add]
    rw [eq_sub_of_add_eq h, sub_smul, add_smul,
      p_mul_natCast_smul_eq_zero p _ x.toSubmodule.2, sub_zero]
  zero_smul _ := by ext1; simp

/-- Additive equivalence identifying `PTimesSubmoduleFp p W` with `pTimesSubmodule p`. -/
def pTimesFpEquiv (p : ℕ) {W : Type*} [AddCommGroup W] [Module (ZMod (p ^ 2)) W] :
    PTimesSubmoduleFp p W ≃+ pTimesSubmodule p (R := ZMod (p ^ 2)) (W := W) where
  toFun := PTimesSubmoduleFp.toSubmodule; invFun := PTimesSubmoduleFp.ofSubmodule
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp] theorem pTimesFpEquiv_apply (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] (x : PTimesSubmoduleFp p W) :
    pTimesFpEquiv p x = x.toSubmodule := by simp [pTimesFpEquiv]
@[simp] theorem pTimesFpEquiv_symm_apply (p : ℕ) {W : Type*} [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] (y : pTimesSubmodule p (R := ZMod (p ^ 2)) (W := W)) :
    (pTimesFpEquiv p).symm y = ⟨y⟩ := by simp [pTimesFpEquiv]

/-- The induced $\mathbb{F}_p G$-representation on $pW$ for a $(\mathbb{Z}/p^2\mathbb{Z})G$-module
$W$. -/
def pTimesFpRep (p : ℕ) [Fact p.Prime] {G W : Type*} [Monoid G] [AddCommGroup W]
    [Module (ZMod (p ^ 2)) W] (ρW : Representation (ZMod (p ^ 2)) G W) :
    Representation (ZMod p) G (PTimesSubmoduleFp p W) where
  toFun g :=
    { toFun := fun x ↦ ⟨⟨ρW g x.toSubmodule.1, pTimesSubmodule_le_comap p ρW g x.toSubmodule.2⟩⟩
      map_add' := fun _ _ ↦ by ext1; ext1; simp
      map_smul' := fun _ _ ↦ by ext1; ext1; simp }
  map_one' := by ext1 x; ext1; ext1; simp
  map_mul' _ _ := by ext1 x; ext1; ext1; simp

@[simp] theorem pTimesFpRep_apply_toSubmodule (p : ℕ) [Fact p.Prime] {G W : Type*} [Monoid G]
    [AddCommGroup W] [Module (ZMod (p ^ 2)) W] (ρW : Representation (ZMod (p ^ 2)) G W) (g : G)
    (x : PTimesSubmoduleFp p W) :
    (pTimesFpRep p ρW g x).toSubmodule.1 = ρW g x.toSubmodule.1 := by simp [pTimesFpRep]

/-- `LiftingRepresentations.tex`, `\label{lem: ppower}`: if $W$ is a free
$(\mathbb{Z}/p^2\mathbb{Z})$-module equipped with a $(\mathbb{Z}/p^2\mathbb{Z})G$-action, then
$W / pW \cong pW$ as $\mathbb{F}_p G$-modules via multiplication by $p$. -/
theorem pTimesSubmodule_isoRep_quotientPrimeRep (p : ℕ) [Fact p.Prime] {G W : Type*}
    [Monoid G] [AddCommGroup W] [Module (ZMod (p ^ 2)) W] [Module.Free (ZMod (p ^ 2)) W]
    (ρW : Representation (ZMod (p ^ 2)) G W) :
    IsoRep (quotientPrimeRep p ρW) (pTimesFpRep p ρW) := by
  let φ : W →+ PTimesSubmoduleFp p W :=
    { toFun := PTimesSubmoduleFp.mk p, map_zero' := by ext1; ext1; simp
      map_add' := fun _ _ ↦ by ext1; ext1; simp [smul_add] }
  let L := QuotientModP.liftAddHom p (R := ZMod (p ^ 2)) φ
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro x hx; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    rw [QuotientModP.mk_eq_zero_iff, ← p_smul_eq_zero_iff_mem_pTimesSubmodule p w]
    simpa [L, QuotientModP.liftAddHom_mk, φ] using congrArg (fun z ↦ z.toSubmodule.1) hx
  have hsurj : Function.Surjective L := by
    rintro ⟨⟨y, hy⟩⟩; rw [mem_pTimesSubmodule_iff] at hy; rcases hy with ⟨w, rfl⟩
    exact ⟨QuotientModP.mk p (R := ZMod (p ^ 2)) w,
      by ext1; ext1; simp [L, QuotientModP.liftAddHom_mk, φ]⟩
  rw [isoRep_iff]; refine ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun g x ↦ ?_⟩
  rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩; ext1; ext1
  simp only [quotientPrimeRep_apply_mk, pTimesFpRep_apply_toSubmodule]
  change (L (QuotientModP.mk p (R := ZMod (p ^ 2)) (ρW g w))).toSubmodule.1 =
    ρW g (L (QuotientModP.mk p (R := ZMod (p ^ 2)) w)).toSubmodule.1
  simp [L, QuotientModP.liftAddHom_mk, φ]

/-- A finite $(\mathbb{Z}/p^s\mathbb{Z})$-basis `b : Module.Basis ι (ZMod (p ^ s)) W` with
`1 ≤ s` induces an $\mathbb{F}_p$-linear isomorphism
$W / pW \simeq_{\mathbb{F}_p} (\iota \to \mathbb{F}_p)$. -/
noncomputable def quotientModPLinearEquiv (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s)
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod (p ^ s)) W]
    (b : Module.Basis ι (ZMod (p ^ s)) W) :
    QuotientModP p (ZMod (p ^ s)) W ≃ₗ[ZMod p] (ι → ZMod p) :=
  let π := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p)
  let f : W →+ (ι → ZMod p) :=
    { toFun := fun w i ↦ π (b.equivFun w i), map_zero' := by ext i; simp
      map_add' := fun _ _ ↦ by ext i; simp [map_add] }
  let toLin := QuotientModP.liftAddHom p (R := ZMod (p ^ s)) f
  have hleft : ∀ x : QuotientModP p (ZMod (p ^ s)) W, QuotientModP.mk p (R := ZMod (p ^ s))
      (b.equivFun.symm fun i ↦ ((toLin x i).val : ZMod (p ^ s))) = x := by
    intro x; rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    rw [QuotientModP.mk_eq_mk_iff, mem_pTimesSubmodule_iff]
    refine ⟨-(b.equivFun.symm fun i ↦ (((b.equivFun w i).val / p : ℕ) : ZMod (p ^ s))),
      b.equivFun.injective ?_⟩
    ext i; simp only [map_neg, map_smul, map_sub, b.equivFun.apply_symm_apply, Pi.neg_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, toLin, QuotientModP.liftAddHom_mk, f,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    let c := b.equivFun w i
    have : NeZero (p ^ s) := ⟨pow_ne_zero s (Nat.Prime.pos Fact.out).ne'⟩
    have hval : (π c).val = c.val % p := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hcast : ((c.val % p : ℕ) : ZMod (p ^ s)) +
        (p : ZMod (p ^ s)) * ((c.val / p : ℕ) : ZMod (p ^ s)) = c := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
    change (p : ZMod (p ^ s)) * -((c.val / p : ℕ) : ZMod (p ^ s)) = ((π c).val : ZMod (p ^ s)) - c
    rw [hval, mul_neg, eq_sub_of_add_eq' hcast, neg_sub]
  have hright : ∀ v : ι → ZMod p, toLin (QuotientModP.mk p (R := ZMod (p ^ s))
      (b.equivFun.symm fun i ↦ ((v i).val : ZMod (p ^ s)))) = v := by
    intro v; ext i; dsimp only [toLin, f, π]; have : NeZero p := ⟨(Nat.Prime.pos Fact.out).ne'⟩
    rw [QuotientModP.liftAddHom_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      b.equivFun.apply_symm_apply, ZMod.castHom_apply,
      ZMod.cast_natCast (dvd_pow_self p (Nat.ne_zero_of_lt hs)), ZMod.natCast_zmod_val]
  { toLinearMap := toLin, left_inv := hleft, right_inv := hright
    invFun := fun v ↦
      QuotientModP.mk p (R := ZMod (p ^ s)) (b.equivFun.symm fun i ↦ ((v i).val : ZMod (p ^ s))) }

@[simp] theorem quotientModPLinearEquiv_apply_mk (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s)
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod (p ^ s)) W]
    (b : Module.Basis ι (ZMod (p ^ s)) W) (w : W) (i : ι) :
    quotientModPLinearEquiv p s hs b (QuotientModP.mk p (R := ZMod (p ^ s)) w) i =
      ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p) (b.repr w i) := by
  simp [quotientModPLinearEquiv, Module.Basis.equivFun_apply]

@[simp] theorem quotientModPLinearEquiv_symm_apply (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s)
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod (p ^ s)) W]
    (b : Module.Basis ι (ZMod (p ^ s)) W) (v : ι → ZMod p) :
    (quotientModPLinearEquiv p s hs b).symm v =
      QuotientModP.mk p (R := ZMod (p ^ s)) (∑ i : ι, ((v i).val : ZMod (p ^ s)) • b i) := by
  simp [quotientModPLinearEquiv, Module.Basis.equivFun_symm_apply]

/-- If $W$ has a finite $(\mathbb{Z}/p^s\mathbb{Z})$-basis indexed by `ι` with `1 ≤ s`, then
$\dim_{\mathbb{F}_p}(W/pW) = |\iota|$. -/
theorem QuotientModP.finrank_of_basis (p s : ℕ) [Fact p.Prime] (hs : 1 ≤ s)
    {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module (ZMod (p ^ s)) W]
    (b : Module.Basis ι (ZMod (p ^ s)) W) :
    Module.finrank (ZMod p) (QuotientModP p (ZMod (p ^ s)) W) = Fintype.card ι := by
  rw [(quotientModPLinearEquiv p s hs b).finrank_eq, Module.finrank_pi]

end PTimesModule

section PascalLemma

/-- The strictly lower-triangular shifted Pascal matrix $a_0 = a - I$. -/
def pascalSubOne (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R := pascalMatrix R n - 1

theorem pascalSubOne_def (R : Type*) [Ring R] (n : ℕ) :
    pascalSubOne R n = pascalMatrix R n - 1 := by simp [pascalSubOne]

@[simp] theorem pascalSubOne_apply (R : Type*) [Ring R] (n : ℕ) (i j : Fin n) :
    pascalSubOne R n i j = if i = j then 0 else (Nat.choose i.1 j.1 : R) := by
  simp only [pascalSubOne, Matrix.sub_apply, pascalMatrix_apply, Matrix.one_apply]
  split_ifs with hij <;> simp [hij]

theorem pascalSubOne_apply_of_le (R : Type*) [Ring R] {n : ℕ} {i j : Fin n} (hij : i.1 ≤ j.1) :
    pascalSubOne R n i j = 0 := by
  rw [pascalSubOne_apply, ite_eq_left_iff]; intro heq
  rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_ne hij (fun h ↦ heq (Fin.ext h))), Nat.cast_zero]

theorem pascalSubOne_apply_of_lt (R : Type*) [Ring R] {n : ℕ} {i j : Fin n} (hji : j.1 < i.1) :
    pascalSubOne R n i j = (Nat.choose i.1 j.1 : R) := by
  rw [pascalSubOne_apply, ite_eq_right_iff]; intro h; subst h; exact absurd hji (lt_irrefl _)

/-- Strictly lower-triangular vanishing for powers of $a_0 = a - I$:
`(pascalSubOne R n ^ ℓ) i j = 0` whenever `i.1 < j.1 + ℓ`. -/
theorem pascalSubOne_pow_eq_zero_of_lt (R : Type*) [Ring R] (n ℓ : ℕ) (i j : Fin n)
    (h : i.1 < j.1 + ℓ) : (pascalSubOne R n ^ ℓ) i j = 0 := by
  induction ℓ generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply_ne (fun heq ↦ by subst heq; exact lt_irrefl _ h)]
  | succ ℓ ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 ≤ k.1
    · rw [pascalSubOne_apply_of_le R hik, zero_mul]
    · rw [ih k (by omega), mul_zero]

/-- For `n ≤ ℓ`, `pascalSubOne R n ^ ℓ = 0` (in particular, `pascalSubOne R n ^ n = 0`). -/
theorem pascalSubOne_pow_eq_zero_of_le (R : Type*) [Ring R] {n ℓ : ℕ} (hn : n ≤ ℓ) :
    pascalSubOne R n ^ ℓ = 0 := by
  ext i j; exact pascalSubOne_pow_eq_zero_of_lt R n ℓ i j (by omega)

/-- Subdiagonal entry formula for powers of `pascalSubOne`:
whenever `i.1 = j.1 + ℓ`, `(pascalSubOne R n ^ ℓ) i j = (Nat.descFactorial i.1 ℓ : R)`. -/
theorem pascalSubOne_pow_subdiag (R : Type*) [Ring R] (n ℓ : ℕ) (i j : Fin n)
    (h : i.1 = j.1 + ℓ) : (pascalSubOne R n ^ ℓ) i j = (Nat.descFactorial i.1 ℓ : R) := by
  induction ℓ generalizing i with
  | zero => have hij : i = j := Fin.ext (by omega); subst hij; simp
  | succ ℓ ih =>
    rw [pow_succ', Matrix.mul_apply]; let k₀ : Fin n := ⟨j.1 + ℓ, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · rw [pascalSubOne_apply_of_lt R (by simp only [k₀]; omega), ih k₀ rfl,
        show i.1 = k₀.1 + 1 by simp only [k₀]; omega, Nat.choose_succ_self_right, ← Nat.cast_mul,
        Nat.succ_descFactorial_succ]
    · intro k _ hne; by_cases hik : i.1 ≤ k.1
      · rw [pascalSubOne_apply_of_le R hik, zero_mul]
      · exact mul_eq_zero_of_right _ (pascalSubOne_pow_eq_zero_of_lt R n ℓ k j
          (by have : k.1 ≠ j.1 + ℓ := fun hv ↦ hne (Fin.ext hv); omega))
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀

/-- First Pascal-power column identity: for $\ell \ge 1$ and $\ell < n$,
$(a_0^\ell)_{\ell+1,1} = \ell!$ and $(a_0^\ell)_{j,1} = 0$ for $j \le \ell$ (in 1-indexed
notation). -/
theorem pascal_pasc1 (R : Type*) [Ring R] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ < n) :
    (pascalSubOne R n ^ ℓ) ⟨ℓ, hℓn⟩ ⟨0, lt_of_lt_of_le hℓ hℓn.le⟩ = (Nat.factorial ℓ : R) ∧
      ∀ j : Fin n, j.1 < ℓ → (pascalSubOne R n ^ ℓ) j ⟨0, lt_of_lt_of_le hℓ hℓn.le⟩ = 0 :=
  ⟨by rw [pascalSubOne_pow_subdiag R n ℓ ⟨ℓ, hℓn⟩ ⟨0, _⟩ (by simp), Nat.descFactorial_self],
   fun j hj ↦ pascalSubOne_pow_eq_zero_of_lt R n ℓ j ⟨0, _⟩ (by simpa using hj)⟩

/-- On the subdiagonal $(a_0^{\ell-1})_{\ell+1,2}$ (0-indexed `(ℓ, 1)`), the entry equals
$\ell!$ for any $1 \le \ell < n$, refuting the literal bound $j \le \ell + 1$. -/
theorem pascal_pasc2_counterexample_entry (R : Type*) [Ring R] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓn : ℓ < n) :
    (pascalSubOne R n ^ (ℓ - 1)) ⟨ℓ, hℓn⟩ ⟨1, lt_of_le_of_lt hℓ hℓn⟩ = (Nat.factorial ℓ : R) := by
  rw [pascalSubOne_pow_subdiag R n (ℓ - 1) ⟨ℓ, hℓn⟩ ⟨1, _⟩ (by simp; omega)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right,
    mul_comm, Nat.factorial_succ]

/-- Counterexample refuting the literal 1-indexed bound $j \le \ell + 1$ for
$(a_0^{\ell-1})_{j,2} = 0$: at $n = 3, \ell = 1, j = 2$ (0-indexed `j = 1`),
$(a_0^0)_{2,2} = 1 \ne 0$. -/
theorem pascal_pasc2_counterexample :
    ¬ ∀ (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 < n) (j : Fin n), j.1 ≤ ℓ →
      (pascalSubOne ℤ n ^ (ℓ - 1)) j ⟨1, by omega⟩ = 0 := by
  intro h; have h1 := h 3 1 (le_refl 1) (by decide) ⟨1, by decide⟩ (le_refl 1); simp at h1

/-- Sharp second-column Pascal-power identity: for $\ell \ge 1$ and $\ell + 1 < n$,
$(a_0^\ell)_{\ell+2,2} = (\ell+1)!$ and $(a_0^{\ell-1})_{j,2} = 0$ for all $j < \ell + 1$
(0-indexed `j.1 < ℓ`). -/
theorem pascal_pasc2_sharp (R : Type*) [Ring R] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 < n) :
    (pascalSubOne R n ^ ℓ) ⟨ℓ + 1, hℓn⟩ ⟨1, by omega⟩ = (Nat.factorial (ℓ + 1) : R) ∧
      ∀ j : Fin n, j.1 < ℓ → (pascalSubOne R n ^ (ℓ - 1)) j ⟨1, by omega⟩ = 0 :=
  ⟨by rw [pascalSubOne_pow_subdiag R n ℓ ⟨ℓ + 1, hℓn⟩ ⟨1, by omega⟩ (by simp; omega),
      Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right, mul_comm,
      Nat.factorial_succ],
   fun j hj ↦ pascalSubOne_pow_eq_zero_of_lt R n (ℓ - 1) j ⟨1, by omega⟩ (by simp; omega)⟩

/-- Third Pascal-power column identity: for $\ell \ge 1$ and $\ell + 1 < n$,
$(a_0^\ell)_{\ell+2,1} = \binom{\ell+1}{\ell-1}\ell!$ and $(a_0^{\ell-1})_{j,2} = 0$ for all
$j < \ell + 1$ (0-indexed `j.1 < ℓ`). -/
theorem pascal_pasc3 (R : Type*) [Ring R] {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 < n) :
    (pascalSubOne R n ^ ℓ) ⟨ℓ + 1, hℓn⟩ ⟨0, by omega⟩ =
        (Nat.choose (ℓ + 1) (ℓ - 1) * Nat.factorial ℓ : R) ∧
      ∀ j : Fin n, j.1 < ℓ → (pascalSubOne R n ^ (ℓ - 1)) j ⟨1, by omega⟩ = 0 := by
  refine ⟨?_, fun j hj ↦ pascalSubOne_pow_eq_zero_of_lt R n (ℓ - 1) j _ (by simp; omega)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  induction k with
  | zero => rw [pow_one, pascalSubOne_apply_of_lt R (by simp)]; simp
  | succ k ih =>
    have ih' := ih (by omega) (by omega : k + 1 + 1 < n); rw [pow_succ', Matrix.mul_apply]
    let m₁ : Fin n := ⟨k + 1, by omega⟩; let m₂ : Fin n := ⟨k + 2, by omega⟩
    have hm12 : m₁ ≠ m₂ := fun h ↦ by have := congrArg Fin.val h; simp [m₁, m₂] at this
    rw [Finset.sum_eq_add_of_mem m₁ m₂ (Finset.mem_univ m₁) (Finset.mem_univ m₂) hm12]
    · have hp1 := (pascal_pasc1 R (by omega : 1 ≤ k + 1) (by omega : k + 1 < n)).1
      rw [pascalSubOne_apply_of_lt R (by simp [m₁]), hp1,
        pascalSubOne_apply_of_lt R (by simp [m₂]),
        show (pascalSubOne R n ^ (k + 1)) m₂ ⟨0, by omega⟩ =
          (Nat.choose (k + 2) k * Nat.factorial (k + 1) : R) by simpa [m₂] using ih']
      simp only [m₁, m₂]
      have hnat : (k + 3).choose (k + 1) * (k + 1).factorial +
          (k + 3).choose (k + 2) * ((k + 2).choose k * (k + 1).factorial) =
          (k + 3).choose (k + 1) * (k + 2).factorial := by
        rw [← Nat.choose_symm (by omega : k + 1 ≤ k + 3), show k + 3 - (k + 1) = 2 by omega,
          ← Nat.choose_symm (by omega : k ≤ k + 2), show k + 2 - k = 2 by omega,
          Nat.choose_succ_self_right (k + 2), ← mul_assoc,
          show (k + 3) * (k + 2).choose 2 = (k + 3).choose 2 * (k + 1) by
            have h := Nat.choose_mul_succ_eq (k + 2) 2
            rw [mul_comm, show k + 2 + 1 - 2 = k + 1 by omega] at h; exact h,
          Nat.factorial_succ (k + 1)]; ring
      have hcast := congrArg (Nat.cast : ℕ → R) hnat
      push_cast at hcast; simpa [Nat.add_assoc] using hcast
    · intro c _ hne; by_cases hc1 : k + 3 ≤ c.1
      · rw [pascalSubOne_apply_of_le R hc1, zero_mul]
      · exact mul_eq_zero_of_right _ (pascalSubOne_pow_eq_zero_of_lt R n (k + 1) c ⟨0, by omega⟩
          (by have h1 : c.1 ≠ k + 1 := fun h ↦ hne.1 (Fin.ext h)
              have h2 : c.1 ≠ k + 2 := fun h ↦ hne.2 (Fin.ext h); simp; omega))

end PascalLemma

section ModPSquared

/-- A matrix over $\mathbb{Z}/p^2\mathbb{Z}$ whose entries are all multiples of $p$. -/
def IsPMultipleMatrix (p : ℕ) {m : Type*} (q : Matrix m m (ZMod (p ^ 2))) : Prop :=
  ∀ i j, ∃ c : ZMod (p ^ 2), q i j = (p : ZMod (p ^ 2)) * c

theorem isPMultipleMatrix_def (p : ℕ) {m : Type*} (q : Matrix m m (ZMod (p ^ 2))) :
    IsPMultipleMatrix p q = ∀ i j, ∃ c : ZMod (p ^ 2), q i j = (p : ZMod (p ^ 2)) * c := by
  simp [IsPMultipleMatrix]

theorem IsPMultipleMatrix.zero (p : ℕ) {m : Type*} :
    IsPMultipleMatrix p (0 : Matrix m m (ZMod (p ^ 2))) := fun _ _ ↦ ⟨0, by simp⟩
theorem IsPMultipleMatrix.add {p : ℕ} {m : Type*} {q₁ q₂ : Matrix m m (ZMod (p ^ 2))}
    (h₁ : IsPMultipleMatrix p q₁) (h₂ : IsPMultipleMatrix p q₂) : IsPMultipleMatrix p (q₁ + q₂) :=
  fun i j ↦ let ⟨c₁, hc₁⟩ := h₁ i j; let ⟨c₂, hc₂⟩ := h₂ i j
  ⟨c₁ + c₂, by simp [hc₁, hc₂, mul_add]⟩
theorem IsPMultipleMatrix.neg {p : ℕ} {m : Type*} {q : Matrix m m (ZMod (p ^ 2))}
    (hq : IsPMultipleMatrix p q) : IsPMultipleMatrix p (-q) := fun i j ↦
  let ⟨c, hc⟩ := hq i j; ⟨-c, by simp [hc]⟩
theorem IsPMultipleMatrix.sub {p : ℕ} {m : Type*} {q₁ q₂ : Matrix m m (ZMod (p ^ 2))}
    (h₁ : IsPMultipleMatrix p q₁) (h₂ : IsPMultipleMatrix p q₂) :
    IsPMultipleMatrix p (q₁ - q₂) := by rw [sub_eq_add_neg]; exact h₁.add h₂.neg
theorem IsPMultipleMatrix.smul {p : ℕ} {m : Type*} {q : Matrix m m (ZMod (p ^ 2))}
    (r : ZMod (p ^ 2)) (hq : IsPMultipleMatrix p q) : IsPMultipleMatrix p (r • q) := fun i j ↦
  let ⟨c, hc⟩ := hq i j; ⟨r * c, by simp [hc]; ring⟩
theorem IsPMultipleMatrix.sum {p : ℕ} {m ι : Type*} (s : Finset ι)
    (f : ι → Matrix m m (ZMod (p ^ 2))) (hf : ∀ k ∈ s, IsPMultipleMatrix p (f k)) :
    IsPMultipleMatrix p (∑ k ∈ s, f k) :=
  Finset.sum_induction f (IsPMultipleMatrix p) (fun _ _ h₁ h₂ ↦ h₁.add h₂) (.zero p) hf
theorem IsPMultipleMatrix.mul_left {p : ℕ} {m : Type*} [Fintype m] (A : Matrix m m (ZMod (p ^ 2)))
    {q : Matrix m m (ZMod (p ^ 2))} (hq : IsPMultipleMatrix p q) :
    IsPMultipleMatrix p (A * q) := fun i j ↦ by
  choose c hc using hq; refine ⟨∑ k : m, A i k * c k j, ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc k j]; ring
theorem IsPMultipleMatrix.mul_right {p : ℕ} {m : Type*} [Fintype m] {q : Matrix m m (ZMod (p ^ 2))}
    (A : Matrix m m (ZMod (p ^ 2))) (hq : IsPMultipleMatrix p q) :
    IsPMultipleMatrix p (q * A) := fun i j ↦ by
  choose c hc using hq; refine ⟨∑ k : m, c i k * A k j, ?_⟩
  rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc i k]; ring
theorem IsPMultipleMatrix.conj {p : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (c : (Matrix m m (ZMod (p ^ 2)))ˣ) {q : Matrix m m (ZMod (p ^ 2))}
    (hq : IsPMultipleMatrix p q) :
    IsPMultipleMatrix p ((c⁻¹ : (Matrix m m (ZMod (p ^ 2)))ˣ).1 * q * c.1) :=
  (hq.mul_left _).mul_right _
theorem IsPMultipleMatrix.mul_eq_zero {p : ℕ} {m : Type*} [Fintype m]
    {q₁ q₂ : Matrix m m (ZMod (p ^ 2))} (h₁ : IsPMultipleMatrix p q₁)
    (h₂ : IsPMultipleMatrix p q₂) : q₁ * q₂ = 0 := by
  ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases h₁ i k with ⟨c₁, hc₁⟩; rcases h₂ k j with ⟨c₂, hc₂⟩
  have hp2 : (p : ZMod (p ^ 2)) * p = 0 := by rw [← Nat.cast_mul, ← pow_two p, ZMod.natCast_self]
  calc q₁ i k * q₂ k j = ((p : ZMod (p ^ 2)) * p) * (c₁ * c₂) := by rw [hc₁, hc₂]; ring
    _ = 0 := by rw [hp2, zero_mul]
theorem IsPMultipleMatrix.p_smul_eq_zero {p : ℕ} {m : Type*} {q : Matrix m m (ZMod (p ^ 2))}
    (hq : IsPMultipleMatrix p q) : (p : ZMod (p ^ 2)) • q = 0 := by
  ext i j; rcases hq i j with ⟨c, hc⟩
  simp [hc, ← mul_assoc, show (p : ZMod (p ^ 2)) * p = 0 by
    rw [← Nat.cast_mul, ← pow_two p, ZMod.natCast_self]]
theorem IsPMultipleMatrix.choose_smul_eq_zero {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hkp : k < p)
    {m : Type*} {q : Matrix m m (ZMod (p ^ 2))} (hq : IsPMultipleMatrix p q) :
    (Nat.choose p k : ZMod (p ^ 2)) • q = 0 := by
  rcases Nat.Prime.dvd_choose_self Fact.out (Nat.ne_of_gt hk) hkp with ⟨d, hd⟩
  rw [hd, Nat.cast_mul, mul_comm (p : ZMod (p ^ 2)), mul_smul, hq.p_smul_eq_zero, smul_zero]
theorem IsPMultipleMatrix.one_add_mul_one_sub {p : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {x : Matrix m m (ZMod (p ^ 2))} (hx : IsPMultipleMatrix p x) :
    (1 + x) * (1 - x) = 1 ∧ (1 - x) * (1 + x) = 1 :=
  ⟨by simp [add_mul, mul_sub, hx.mul_eq_zero hx], by simp [mul_add, sub_mul, hx.mul_eq_zero hx]⟩

theorem isPMultipleMatrix_iff_p_smul_eq_zero {p : ℕ} [Fact p.Prime] {m : Type*}
    (q : Matrix m m (ZMod (p ^ 2))) : IsPMultipleMatrix p q ↔ (p : ZMod (p ^ 2)) • q = 0 :=
  ⟨IsPMultipleMatrix.p_smul_eq_zero, fun h i j ↦
    (p_mul_eq_zero_iff_exists_p_mul p (q i j)).mp (by simpa using congrFun (congrFun h i) j)⟩

theorem glReduceModPow_two_eq_iff_exists_pMultiple {p N : ℕ} [Fact p.Prime]
    (g c₀ : GL (Fin N) (ZMod (p ^ 2))) :
    glReduceModPow p 2 N (by decide) g = glReduceModPow p 2 N (by decide) c₀ ↔
      ∃ y : Matrix (Fin N) (Fin N) (ZMod (p ^ 2)), IsPMultipleMatrix p y ∧
        (g : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) = c₀.1 * (1 + y) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Nat.Prime.pos Fact.out).ne'⟩
  constructor
  · intro h; refine ⟨(c₀⁻¹ * g : GL (Fin N) (ZMod (p ^ 2))).1 - 1, fun i j ↦ ?_, ?_⟩
    · have hij : (glReduceModPow p 2 N (by decide) (c₀⁻¹ * g) : Matrix _ _ _) i j =
          (1 : Matrix (Fin N) (Fin N) (ZMod p)) i j := by
        rw [show glReduceModPow p 2 N (by decide) (c₀⁻¹ * g) = 1 by
          rw [map_mul, map_inv, h, inv_mul_cancel]]; rfl
      rw [glReduceModPow_apply_entry] at hij
      have hsub : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
          (((c₀⁻¹ * g : GL (Fin N) (ZMod (p ^ 2))).1 - 1) i j) = 0 := by
        rw [Matrix.sub_apply, map_sub, hij, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hsub
      rcases hsub with ⟨d, hd⟩; exact ⟨(d : ZMod (p ^ 2)), by
        rw [← ZMod.natCast_zmod_val (((c₀⁻¹ * g : GL (Fin N) (ZMod (p ^ 2))).1 - 1) i j),
          hd, Nat.cast_mul]⟩
    · rw [add_sub_cancel]; change g.1 = (c₀ * (c₀⁻¹ * g) : GL _ _).1; rw [mul_inv_cancel_left]
  · rintro ⟨y, hy, hgy⟩; ext i j
    simp only [glReduceModPow_apply_entry, hgy, Matrix.mul_apply, map_sum, map_mul, map_add,
      Matrix.add_apply, Matrix.one_apply]
    have hy0 : ∀ k, ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (y k j) = 0 :=
      fun k ↦ by rcases hy k j with ⟨d, hd⟩; rw [hd, map_mul, ZMod.castHom_apply,
        ZMod.cast_natCast (dvd_pow_self p (by decide : 2 ≠ 0)), ZMod.natCast_self, zero_mul]
    simp [hy0]

private lemma add_pow_of_isPMultipleMatrix {p : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (A q : Matrix m m (ZMod (p ^ 2))) (hq : IsPMultipleMatrix p q) (k : ℕ) :
    (A + q) ^ k = A ^ k + ∑ j ∈ Finset.range k, A ^ j * q * A ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (A + q) k, ih, add_mul, mul_add, mul_add]
    have hq_tail : (∑ j ∈ Finset.range k, A ^ j * q * A ^ (k - 1 - j)) * q = 0 :=
      (IsPMultipleMatrix.sum _ _ fun j _ ↦ (hq.mul_left _).mul_right _).mul_eq_zero hq
    rw [hq_tail, add_zero, Finset.sum_mul, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one, ← pow_succ A k, Finset.sum_congr rfl fun j hj ↦ by
        have hj' : j < k := Finset.mem_range.mp hj
        rw [Matrix.mul_assoc, ← pow_succ A (k - 1 - j), show k - 1 - j + 1 = k - j by omega]]
    abel

private lemma sum_Ico_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 (n + 1), f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_range_succ, ih]

/-- Equation `(4.1.2)` (`LiftingRepresentations.tex`, lines 347–352): for prime $p$ and
$a_0, q \in M_N(\mathbb{Z}/p^2\mathbb{Z})$ with $q \in p M_N(\mathbb{Z}/p^2\mathbb{Z})$,
$(I + a_0 + q)^p = I + \sum_{k=1}^{p-1} \binom{p}{k} a_0^k + a_0^p +
\sum_{j=0}^{p-1} a_0^j q a_0^{p-1-j}$. -/
theorem one_add_add_pow_prime_mod_sq {p : ℕ} [Fact p.Prime] {m : Type*} [Fintype m]
    [DecidableEq m] (a₀ q : Matrix m m (ZMod (p ^ 2))) (hq : IsPMultipleMatrix p q) :
    (1 + a₀ + q) ^ p =
      1 + ∑ k ∈ Finset.Ico 1 p, (Nat.choose p k : ZMod (p ^ 2)) • a₀ ^ k + a₀ ^ p +
        ∑ j ∈ Finset.range p, a₀ ^ j * q * a₀ ^ (p - 1 - j) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).pos.ne'
  rw [show 1 + a₀ + q = (a₀ + q) + 1 by rw [add_assoc, add_comm 1 (a₀ + q)],
    (Commute.one_right (a₀ + q)).add_pow (p' + 1), Finset.sum_range_succ, Nat.sub_self,
    pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, Finset.sum_range_succ', pow_zero,
    one_pow, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hico : ∑ k ∈ Finset.range p',
      (a₀ + q) ^ (k + 1) * (1 : Matrix m m (ZMod ((p' + 1) ^ 2))) ^ (p' + 1 - (k + 1)) *
        (((p' + 1).choose (k + 1) : ℕ) : Matrix m m (ZMod ((p' + 1) ^ 2))) =
      ∑ k ∈ Finset.Ico 1 (p' + 1), (Nat.choose (p' + 1) k : ZMod ((p' + 1) ^ 2)) • a₀ ^ k := by
    rw [sum_Ico_one_eq_sum_range]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < p' := Finset.mem_range.mp hk
    rw [one_pow, mul_one, ← Nat.cast_comm, ← nsmul_eq_mul,
      add_pow_of_isPMultipleMatrix a₀ q hq (k + 1), smul_add]
    have hzero : ((p' + 1).choose (k + 1) : ℕ) •
        (∑ j ∈ Finset.range (k + 1), a₀ ^ j * q * a₀ ^ (k + 1 - 1 - j)) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod ((p' + 1) ^ 2))]
      exact (IsPMultipleMatrix.sum _ _ fun j _ ↦
        (hq.mul_left _).mul_right _).choose_smul_eq_zero (by omega) (by omega)
    rw [hzero, add_zero, Nat.cast_smul_eq_nsmul]
  rw [hico, add_pow_of_isPMultipleMatrix a₀ q hq (p' + 1)]; abel

/-- Equation `(4.1.3)` (`LiftingRepresentations.tex`, lines 358–361): for $b = I + a_0 + q$ and
unit $c$ with $q \in p M_N(\mathbb{Z}/p^2\mathbb{Z})$,
$b b^c - b^c b = (a_0 a_0^c + q a_0^c + a_0 q^c) - (a_0^c a_0 + a_0^c q + q^c a_0)$. -/
theorem commutator_conj_mod_sq {p : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (a₀ q : Matrix m m (ZMod (p ^ 2))) (c : (Matrix m m (ZMod (p ^ 2)))ˣ)
    (hq : IsPMultipleMatrix p q) :
    (1 + a₀ + q) * (c⁻¹.1 * (1 + a₀ + q) * c.1) -
        (c⁻¹.1 * (1 + a₀ + q) * c.1) * (1 + a₀ + q) =
      (a₀ * (c⁻¹.1 * a₀ * c.1) + q * (c⁻¹.1 * a₀ * c.1) + a₀ * (c⁻¹.1 * q * c.1)) -
        ((c⁻¹.1 * a₀ * c.1) * a₀ + (c⁻¹.1 * a₀ * c.1) * q + (c⁻¹.1 * q * c.1) * a₀) := by
  have hqc := IsPMultipleMatrix.conj c hq
  have hcc : c⁻¹.1 * c.1 = 1 := by change (c⁻¹ * c : (Matrix m m (ZMod (p ^ 2)))ˣ).1 = 1; simp
  rw [show c⁻¹.1 * (1 + a₀ + q) * c.1 = 1 + c⁻¹.1 * a₀ * c.1 + c⁻¹.1 * q * c.1 by
    simp only [mul_add, add_mul, mul_one, Matrix.mul_assoc]; rw [← Matrix.mul_assoc c⁻¹.1, hcc]]
  let X := c⁻¹.1 * a₀ * c.1; let Y := c⁻¹.1 * q * c.1
  have h1 : (1 + a₀ + q) * (1 + X + Y) = 1 + a₀ + q + X + Y +
      (a₀ * X + q * X + a₀ * Y + q * Y) := by simp only [mul_add, add_mul, one_mul, mul_one]; abel
  have h2 : (1 + X + Y) * (1 + a₀ + q) = 1 + a₀ + q + X + Y +
      (X * a₀ + X * q + Y * a₀ + Y * q) := by simp only [mul_add, add_mul, one_mul, mul_one]; abel
  change (1 + a₀ + q) * (1 + X + Y) - (1 + X + Y) * (1 + a₀ + q) =
    (a₀ * X + q * X + a₀ * Y) - (X * a₀ + X * q + Y * a₀)
  rw [h1, h2, hq.mul_eq_zero hqc, hqc.mul_eq_zero hq, add_zero, add_zero]; abel

private lemma mul_one_add_pMultiple_pow {p N : ℕ} (C Cinv y : Matrix (Fin N) (Fin N) (ZMod (p ^ 2)))
    (hCCinv : C * Cinv = 1) (hy : IsPMultipleMatrix p y) (k : ℕ) :
    (C * (1 + y)) ^ k = C ^ k * (1 + ∑ j ∈ Finset.range k, Cinv ^ j * y * C ^ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f : ℕ → Matrix (Fin N) (Fin N) (ZMod (p ^ 2)) := fun j ↦ Cinv ^ j * y * C ^ j
    let S := ∑ j ∈ Finset.range k, f j
    have hzero : (Cinv * S * C) * y = 0 := (((IsPMultipleMatrix.sum _ _ fun j _ ↦
      (hy.mul_left _).mul_right _).mul_left _).mul_right _).mul_eq_zero hy
    have hsum : Cinv * S * C + y = ∑ j ∈ Finset.range (k + 1), f j := by
      rw [Finset.sum_range_succ']; simp only [S, Finset.mul_sum, Finset.sum_mul]
      have hsh : ∑ j ∈ Finset.range k, Cinv * f j * C = ∑ j ∈ Finset.range k, f (j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          simp only [f, pow_succ' Cinv j, pow_succ C j, Matrix.mul_assoc]
      rw [hsh, show f 0 = y by simp [f]]
    have hC : (1 + S) * C = C * (1 + Cinv * S * C) := by
      simp only [mul_add, add_mul, mul_one, one_mul, ← Matrix.mul_assoc, hCCinv]
    have hy1 : (1 + Cinv * S * C) * (1 + y) = 1 + (Cinv * S * C + y) := by
      simp [mul_add, add_mul, hzero, add_assoc]
    rw [pow_succ (C * (1 + y)) k, ih, pow_succ C k, Matrix.mul_assoc (C ^ k) (1 + S),
      ← Matrix.mul_assoc (1 + S) C, hC, Matrix.mul_assoc C, hy1, hsum, Matrix.mul_assoc]

/-- Elementary Schur–Zassenhaus / $Q$-conjugation lemma over $\mathbb{Z}/p^2\mathbb{Z}$:
if $p \nmid m$, $c_0^m = 1$, $g^m = 1$, and $g = c_0 (1 + y)$ with
$y \in p M_N(\mathbb{Z}/p^2\mathbb{Z})$, then there exists $x \in p M_N(\mathbb{Z}/p^2\mathbb{Z})$
with $(1+x)(1-x) = 1 = (1-x)(1+x)$ and $(1-x) g (1+x) = c_0$. -/
theorem exists_conj_one_add_pMultiple_eq {p N m : ℕ} [Fact p.Prime] (hm : ¬ p ∣ m)
    (c₀ g : GL (Fin N) (ZMod (p ^ 2))) (hc₀ : c₀ ^ m = 1) (hg : g ^ m = 1)
    (hy : ∃ y : Matrix (Fin N) (Fin N) (ZMod (p ^ 2)), IsPMultipleMatrix p y ∧
      (g : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) = c₀.1 * (1 + y)) :
    ∃ x : Matrix (Fin N) (Fin N) (ZMod (p ^ 2)),
      IsPMultipleMatrix p x ∧ (1 + x) * (1 - x) = 1 ∧ (1 - x) * (1 + x) = 1 ∧
        (1 - x) * (g : Matrix (Fin N) (Fin N) (ZMod (p ^ 2))) * (1 + x) = c₀.1 := by
  rcases hy with ⟨y, hy, hgy⟩
  let Mat := Matrix (Fin N) (Fin N) (ZMod (p ^ 2))
  let C : Mat := c₀; let Cinv : Mat := (c₀⁻¹ : GL (Fin N) (ZMod (p ^ 2)))
  have hCCinv : C * Cinv = 1 := by change (c₀ * c₀⁻¹ : GL _ _).1 = 1; simp
  let f : ℕ → Mat := fun k ↦ Cinv ^ k * y * C ^ k
  have hSm : ∑ j ∈ Finset.range m, f j = 0 := by
    have h1 := mul_one_add_pMultiple_pow C Cinv y hCCinv hy m
    rw [show (C * (1 + y)) ^ m = 1 by rw [← hgy]; simpa [C] using congrArg Units.val hg,
      show C ^ m = 1 by simpa [C] using congrArg Units.val hc₀, one_mul] at h1
    exact add_eq_left.mp h1.symm
  let T := ∑ k ∈ Finset.range m, (k : ZMod (p ^ 2)) • f k
  have hm_ne : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hfm : f (m' + 1) = y := by
    have hCinvm : Cinv ^ (m' + 1) = 1 := by
      simpa [Cinv] using congrArg Units.val
        (show (c₀⁻¹) ^ (m' + 1) = 1 by rw [inv_pow, hc₀, inv_one])
    simp [f, show C ^ (m' + 1) = 1 by simpa [C] using congrArg Units.val hc₀, hCinvm]
  have hT_tel : Cinv * T * C - T = ((m' + 1 : ℕ) : ZMod (p ^ 2)) • y := by
    have h1 : Cinv * T * C =
        (∑ k ∈ Finset.range m', (k : ZMod (p ^ 2)) • f (k + 1)) + (m' : ZMod (p ^ 2)) • y := by
      rw [← hfm, ← Finset.sum_range_succ]
      simp only [T, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
      exact Finset.sum_congr rfl fun k _ ↦ by
        congr 1; simp only [f, pow_succ' Cinv k, pow_succ C k, mul_assoc]
    have hT_sp : T = ∑ k ∈ Finset.range m', ((k + 1 : ℕ) : ZMod (p ^ 2)) • f (k + 1) := by
      dsimp only [T]; rw [Finset.sum_range_succ', Nat.cast_zero, zero_smul, add_zero]
    have hSm_sp : ∑ k ∈ Finset.range m', f (k + 1) = -y := by
      rw [eq_neg_iff_add_eq_zero, ← show f 0 = y by simp [f], ← Finset.sum_range_succ' f m', hSm]
    rw [h1, hT_sp, add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ ↦
      by rw [Nat.cast_succ, add_smul, one_smul, sub_add_eq_sub_sub, sub_self, zero_sub],
      Finset.sum_neg_distrib, hSm_sp, neg_neg, Nat.cast_succ, add_smul, one_smul, add_comm]
  let v := ZMod.unitOfCoprime (m' + 1)
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm.pow_right 2)
  have hum : v⁻¹.1 * ((m' + 1 : ℕ) : ZMod (p ^ 2)) = 1 := by simp [v]
  let x := v⁻¹.1 • T
  have hx_mult : IsPMultipleMatrix p x :=
    (IsPMultipleMatrix.sum _ _ fun k _ ↦ ((hy.mul_left _).mul_right _).smul _).smul v⁻¹.1
  have hx_eq : Cinv * x * C - x = y := by
    simp only [x, mul_smul_comm, smul_mul_assoc, ← smul_sub, hT_tel, smul_smul, hum, one_smul]
  have hinv := hx_mult.one_add_mul_one_sub; refine ⟨x, hx_mult, hinv.1, hinv.2, ?_⟩
  have hp : (1 + y) * (1 + x) = 1 + Cinv * x * C := by
    rw [← show y + x = Cinv * x * C by rw [← hx_eq]; abel]
    simp [mul_add, add_mul, hy.mul_eq_zero hx_mult, add_assoc]
  have hC : C * (1 + Cinv * x * C) = (1 + x) * C := by
    simp only [mul_add, add_mul, mul_one, one_mul, ← mul_assoc, hCCinv]
  calc (1 - x) * (g : Mat) * (1 + x) = (1 - x) * (C * ((1 + y) * (1 + x))) := by
        rw [hgy]; simp only [C, mul_assoc]
    _ = ((1 - x) * (1 + x)) * C := by rw [hp, hC, mul_assoc]
    _ = C := by rw [hinv.2, one_mul]

end ModPSquared

section BlockMatrices

/-- Extract the $(i, j)$-th $r \times r$ block of an $((n+1)r) \times ((n+1)r)$ matrix under
`finProdFinEquiv : Fin (n + 1) × Fin r ≃ Fin ((n + 1) * r)`. -/
def blockEntry {R : Type*} (n r : ℕ) (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R)
    (i j : Fin (n + 1)) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun a b ↦ A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))

@[simp] theorem blockEntry_apply {R : Type*} (n r : ℕ)
    (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) (a b : Fin r) :
    blockEntry n r A i j a b = A (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := by
  simp [blockEntry]

theorem blockEntry_ext {R : Type*} (n r : ℕ)
    {A B : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R}
    (h : ∀ i j : Fin (n + 1), blockEntry n r A i j = blockEntry n r B i j) : A = B := by
  ext u v; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective v; simpa using congrFun (congrFun (h i j) a) b

/-- The Kronecker-style block matrix $M \otimes B$ of size $(n+1)r \times (n+1)r$, with
$(i, j)$-block equal to `M i j • B`. -/
def blockKron {R : Type*} [Semiring R] (n r : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (B : Matrix (Fin r) (Fin r) R) : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R :=
  Matrix.of fun u v ↦
    let pu := finProdFinEquiv.symm u; let pv := finProdFinEquiv.symm v; M pu.1 pv.1 * B pu.2 pv.2

/-- The block-diagonal matrix $\mathrm{diag}(D_0, \dots, D_n)$ of size $(n+1)r \times (n+1)r$. -/
def blockDiagMat {R : Type*} [Semiring R] (n r : ℕ) (D : Fin (n + 1) → Matrix (Fin r) (Fin r) R) :
    Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R :=
  Matrix.of fun u v ↦ let pu := finProdFinEquiv.symm u; let pv := finProdFinEquiv.symm v
    if pu.1 = pv.1 then D pu.1 pu.2 pv.2 else 0

@[simp] theorem blockEntry_zero {R : Type*} [Zero R] (n r : ℕ) (i j : Fin (n + 1)) :
    blockEntry n r (0 : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) i j = 0 := by ext; simp
@[simp] theorem blockEntry_add {R : Type*} [Add R] (n r : ℕ)
    (A B : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (A + B) i j = blockEntry n r A i j + blockEntry n r B i j := by ext; simp
@[simp] theorem blockEntry_sub {R : Type*} [Sub R] (n r : ℕ)
    (A B : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (A - B) i j = blockEntry n r A i j - blockEntry n r B i j := by ext; simp
@[simp] theorem blockEntry_neg {R : Type*} [Neg R] (n r : ℕ)
    (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (-A) i j = -blockEntry n r A i j := by ext; simp
@[simp] theorem blockEntry_smul {α R : Type*} [SMul α R] (n r : ℕ) (c : α)
    (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (c • A) i j = c • blockEntry n r A i j := by ext; simp

@[simp] theorem blockEntry_one {R : Type*} [Zero R] [One R] (n r : ℕ) (i j : Fin (n + 1)) :
    blockEntry n r (1 : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) i j =
      if i = j then 1 else 0 := by
  ext a b; simp only [blockEntry_apply]; split_ifs with hij
  · subst hij; simp [Matrix.one_apply]
  · rw [Matrix.one_apply_ne (fun h ↦ hij (congrArg Prod.fst (finProdFinEquiv.injective h))),
      Matrix.zero_apply]

theorem blockEntry_mul {R : Type*} [NonUnitalNonAssocSemiring R] (n r : ℕ)
    (A B : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (A * B) i j =
      ∑ k : Fin (n + 1), blockEntry n r A i k * blockEntry n r B k j := by
  ext a b; simp only [blockEntry_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

@[simp] theorem blockEntry_blockKron {R : Type*} [Semiring R] (n r : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (B : Matrix (Fin r) (Fin r) R)
    (i j : Fin (n + 1)) : blockEntry n r (blockKron n r M B) i j = M i j • B := by
  ext a b; simp only [blockKron, blockEntry_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    Matrix.smul_apply, smul_eq_mul]

@[simp] theorem blockEntry_blockDiagMat {R : Type*} [Semiring R] (n r : ℕ)
    (D : Fin (n + 1) → Matrix (Fin r) (Fin r) R) (i j : Fin (n + 1)) :
    blockEntry n r (blockDiagMat n r D) i j = if i = j then D i else 0 := by
  ext a b; simp only [blockDiagMat, blockEntry_apply, Matrix.of_apply, Equiv.symm_apply_apply]
  split_ifs <;> simp

theorem blockEntry_blockDiagMat_mul {R : Type*} [Semiring R] (n r : ℕ)
    (D : Fin (n + 1) → Matrix (Fin r) (Fin r) R)
    (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R) (i j : Fin (n + 1)) :
    blockEntry n r (blockDiagMat n r D * A) i j = D i * blockEntry n r A i j := by
  rw [blockEntry_mul]; simp
theorem blockEntry_mul_blockDiagMat {R : Type*} [Semiring R] (n r : ℕ)
    (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) R)
    (D : Fin (n + 1) → Matrix (Fin r) (Fin r) R) (i j : Fin (n + 1)) :
    blockEntry n r (A * blockDiagMat n r D) i j = blockEntry n r A i j * D j := by
  rw [blockEntry_mul]; simp

@[simp] theorem blockKron_one_one {R : Type*} [Semiring R] (n r : ℕ) :
    blockKron n r (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) 1 = 1 := by
  apply blockEntry_ext; intro i j; rw [blockEntry_blockKron, blockEntry_one]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
theorem blockKron_one_mul {R : Type*} [Semiring R] (n r : ℕ)
    (M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    blockKron n r M₁ 1 * blockKron n r M₂ 1 = blockKron n r (M₁ * M₂) 1 := by
  apply blockEntry_ext; intro i j; rw [blockEntry_mul, blockEntry_blockKron]
  simp only [blockEntry_blockKron, smul_mul_assoc, one_mul, smul_smul, ← Finset.sum_smul,
    Matrix.mul_apply]
@[simp] theorem blockKron_one_pow {R : Type*} [Semiring R] (n r : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) :
    (blockKron n r M 1) ^ k = blockKron n r (M ^ k) 1 := by
  induction k with | zero => simp | succ k ih => rw [pow_succ, pow_succ, ih, blockKron_one_mul]

@[simp] theorem blockDiagMat_one {R : Type*} [Semiring R] (n r : ℕ) :
    blockDiagMat n r (fun _ : Fin (n + 1) ↦ (1 : Matrix (Fin r) (Fin r) R)) = 1 := by
  apply blockEntry_ext; intro i j; simp
theorem blockDiagMat_mul {R : Type*} [Semiring R] (n r : ℕ)
    (D₁ D₂ : Fin (n + 1) → Matrix (Fin r) (Fin r) R) :
    blockDiagMat n r D₁ * blockDiagMat n r D₂ = blockDiagMat n r (fun i ↦ D₁ i * D₂ i) := by
  apply blockEntry_ext; intro i j; simp only [blockEntry_blockDiagMat_mul, blockEntry_blockDiagMat]
  split_ifs <;> simp

theorem isPMultipleMatrix_iff_blockEntry (p n r : ℕ)
    (A : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2))) :
    IsPMultipleMatrix p A ↔ ∀ i j : Fin (n + 1), IsPMultipleMatrix p (blockEntry n r A i j) := by
  refine ⟨fun h i j _ _ ↦ h _ _, fun h u v ↦ ?_⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective v; exact h i j a b

end BlockMatrices

end Papers.arxiv_2411_16379
