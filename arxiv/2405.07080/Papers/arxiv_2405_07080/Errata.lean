module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Allen, José J. La Luz, Stephen
   Majewicz, Marcos Zyman, "Pseudocentralizers and the Chermak Delgado Measure of the Mod
   $p^{n}$ Heisenberg Group", arXiv:2405.07080, https://arxiv.org/abs/2405.07080. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07080.Heisenberg


/-!
# Formalization Notes, Sharp Repairs, and Non-Vacuity Checks (`arXiv:2405.07080`)

This module formalizes compiling counterexamples on genuine `ModHeisenberg` and `GroupExtension`
carriers for the mathematical errata and proof discrepancies in the compiled source of
Allen–La Luz–Majewicz–Zyman (`arXiv:2405.07080`), together with sharp repairs and concrete
non-degenerate sanity checks:

1. **Short exact sequence failure at $n = 1$ (Section 1 and Lemma `short`)**:
   The paper introduces $n > 0$ and asserts a short exact sequence
   $1 \to (\mathbb{Z}/p\mathbb{Z})^3 \xrightarrow{f} \mathcal{H}(p^n) \xrightarrow{q}
   \mathcal{H}(p^{n-1}) \to 1$ with $f(a_1, a_2, a_3) = (a_1 p^{n-1}, a_2 p^{n-1}, a_3 p^{n-1})$.
   At $n = 1$ (for every prime $p$), $f$ fails to be a group homomorphism and no `GroupExtension`
   of $\mathcal{H}(1)$ by $(\mathbb{Z}/p\mathbb{Z})^3$ with middle group $\mathcal{H}(p)$ exists
   at all, since $(\mathbb{Z}/p\mathbb{Z})^3$ is commutative while $\mathcal{H}(p)$ is
   non-abelian of the same order $p^3$. Sharp repair: the extension holds iff $n \ge 2$
   (`heisenbergExtension_iff_two_le`), while `card_ker_heisenbergProj` and
   `card_pseudocentralizer_heisenbergProj` hold for all $n \ge 1$.

2. **Centralizer-kernel lifting failure at $p = 2$ (Lemma `l:BetaEquiv`)**:
   The compiled statement claims that when $\alpha(x) \sim \alpha(y)$ in
   $\mathcal{H}(p^{n-\nu(h)})$ for $x, y \in C(h)$, an element of the form
   $(r'_1, 0, r'_3)^{p^{n-\nu(h)}}$ with $0 \le r'_1, r'_3 < p^{\nu(h)}$ lies in
   $C(h) \cap \ker \alpha$ and satisfies $x \sim y (r'_1, 0, r'_3)^{p^{n-\nu(h)}}$.
   This fails at $p = 2$ whenever $n \ge 2$ and $1 \le \nu(h) < n$ (explicitly at $p = 2, n = 2$,
   $h = (2, 0, 0)$, $x = (2, 0, 2)$, $y = 1$): forcing $x \sim y (r'_1, 0, r'_3)^{2^{n-\nu(h)}}$
   forces $r'_1, r'_3$ odd, making $\binom{2^{n-\nu(h)}}{2} r'_1 r'_3$ not divisible by
   $2^{n-\nu(h)}$, so $(r'_1, 0, r'_3)^{2^{n-\nu(h)}} \notin \ker \alpha$. Sharp repairs hold
   even for arbitrary $x, y \in \mathcal{H}(p^n)$ when dropping $\in \ker \alpha$
   (`betaEquiv_repair_drop_ker`) or replacing the power by
   $(r'_1 p^{n-\nu(h)}, 0, r'_3 p^{n-\nu(h)})$ (`betaEquiv_repair_mkVec`), and the literal
   power-in-kernel conclusion holds for all odd primes $p \ne 2$ (`betaEquiv_repair_odd_prime`).

3. **Proof-only unit-claim and supercommuting setup discrepancies (Theorems `main1`/`main` and
   Remark `r:Super`/Definition `d:Proper`)**:
   In the proof of Case I of Theorem `main1` (and Theorem `main`), the integer
   $r_2 = r_{13} r_{21} p^{k_{13}+k_{21}-k_{11}-\mu(2)} - r_{11} r_{23} p^{k_{23}-\mu(2)}$ need
   not be a unit in $\mathbb{Z}/p^n\mathbb{Z}$ (counterexample at $p = 3, n = 2$,
   $h_1 = (1, 0, 1)$, $h_2 = (1, 0, 4)$, where $r_2 = -3$ is divisible by $3$; likewise
   $\widehat{r}_2 = -3$ in Case II at $p = 3, n = 4$). Moreover, a special generating set
   $\{h_1, h_2\}$ with commuting $h_1, h_2$ and $\nu(S^\dagger) = \nu(h_1)$ need not have $h_2$
   supercommuting with $h_1$ before passing to the modified special generating set of Lemma
   `super` (counterexample at $p = 3, n = 3$, $h_1 = (3, 0, 0)$, $h_2 = (3, 0, 9)$).

4. **Non-vacuity sanity checks**:
   Explicit cardinality, extension, centralizer, and pseudocentralizer verifications on
   non-degenerate `ModHeisenberg (p^n)` benchmarks (`p = 2, n = 2` and `p = 3, n = 2`).
-/

@[expose] public section

namespace Papers.arxiv_2405_07080

open Subgroup TauCeti

section Erratum1

/-- The map `(a₁, a₂, a₃) ↦ (a₁, a₂, a₃)` from `(ZMod p)³` into `ModHeisenberg p` obtained by
specializing `f` in Lemma `short` to `n = 1` (since `p ^ (1 - 1) = 1`). -/
def heisenbergInclAtOne (p : ℕ)
    (a : Multiplicative (ZMod p × ZMod p × ZMod p)) : ModHeisenberg p :=
  let v := Multiplicative.toAdd a
  mkVec v.1 v.2.1 v.2.2

/-- Evaluational expansion of `heisenbergInclAtOne`. -/
@[simp, grind =]
theorem heisenbergInclAtOne_apply (p : ℕ)
    (a : Multiplicative (ZMod p × ZMod p × ZMod p)) :
    heisenbergInclAtOne p a =
      mkVec (Multiplicative.toAdd a).1 (Multiplicative.toAdd a).2.1
        (Multiplicative.toAdd a).2.2 := rfl

/-- The raw formula `(a₁ p^{n-1}, a₂ p^{n-1}, a₃ p^{n-1})` from Lemma `short` for arbitrary `n`. -/
def heisenbergInclRaw (p n : ℕ)
    (a : Multiplicative (ZMod p × ZMod p × ZMod p)) : ModHeisenberg (p ^ n) :=
  let v := Multiplicative.toAdd a
  mkVec ((v.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
    ((v.2.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
    ((v.2.2.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))

/-- Evaluational expansion of `heisenbergInclRaw`. -/
@[simp, grind =]
theorem heisenbergInclRaw_apply (p n : ℕ)
    (a : Multiplicative (ZMod p × ZMod p × ZMod p)) :
    heisenbergInclRaw p n a =
      mkVec (((Multiplicative.toAdd a).1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
        (((Multiplicative.toAdd a).2.1.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1))
        (((Multiplicative.toAdd a).2.2.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) :=
  rfl

private lemma one_ne_zero_zmod_of_one_lt {r : ℕ} (hr : 1 < r) : (1 : ZMod r) ≠ 0 := by
  have : NeZero r := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_one'' hr.ne', ZMod.val_zero] at hv
  omega

/-- **Erratum 1 (part 1a, general prime `p`)**: at `n = 1`, `heisenbergInclAtOne p` fails to
preserve multiplication for every prime `p`. -/
theorem heisenbergInclAtOne_not_mul {p : ℕ} (hp : p.Prime) :
    ∃ a b : Multiplicative (ZMod p × ZMod p × ZMod p),
      heisenbergInclAtOne p (a * b) ≠
        heisenbergInclAtOne p a * heisenbergInclAtOne p b := by
  refine ⟨Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 0, 1), ?_⟩
  intro h
  have hz := congrArg HeisenbergGroup.z h
  simp only [heisenbergInclAtOne, toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add, mkVec_mul, mul_one] at hz
  exact one_ne_zero_zmod_of_one_lt hp.one_lt hz.symm

/-- **Erratum 1 (part 1a, no homomorphism)**: at `n = 1`, no group homomorphism agrees with
`heisenbergInclAtOne p`. -/
theorem heisenbergInclAtOne_not_hom {p : ℕ} (hp : p.Prime) :
    ¬ ∃ φ : Multiplicative (ZMod p × ZMod p × ZMod p) →* ModHeisenberg p,
      ∀ a, φ a = heisenbergInclAtOne p a := by
  rintro ⟨φ, hφ⟩
  obtain ⟨a, b, hab⟩ := heisenbergInclAtOne_not_mul hp
  apply hab
  rw [← hφ, ← hφ, ← hφ, map_mul]

/-- **Erratum 1 (part 1a, raw `p ^ (n - 1)` formula at `n = 1`)**: `heisenbergInclRaw p 1` fails
multiplicativity for every prime `p`. -/
theorem heisenbergInclRaw_at_one_not_mul {p : ℕ} (hp : p.Prime) :
    ∃ a b : Multiplicative (ZMod p × ZMod p × ZMod p),
      heisenbergInclRaw p 1 (a * b) ≠
        heisenbergInclRaw p 1 a * heisenbergInclRaw p 1 b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1val : (1 : ZMod p).val = 1 := ZMod.val_one'' hp.one_lt.ne'
  refine ⟨Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd (0, 0, 1), ?_⟩
  intro h
  have hz := congrArg HeisenbergGroup.z h
  simp only [heisenbergInclRaw, toAdd_mul, toAdd_ofAdd, Prod.fst_add, Prod.snd_add,
    add_zero, zero_add, Nat.sub_self, pow_zero, mul_one, ZMod.val_zero, Nat.cast_zero,
    h1val, Nat.cast_one, mkVec_mul] at hz
  exact one_ne_zero_zmod_of_one_lt (by simpa using hp.one_lt) hz.symm

/-- **Erratum 1 (concrete witness at `p = 2, n = 1`)**: `(1, 0, 0) * (0, 0, 1) = (1, 1, 1)` in
`ModHeisenberg 2`, whereas `heisenbergInclAtOne 2` would require `(1, 0, 1)`. -/
theorem heisenbergInclAtOne_two_witness :
    heisenbergInclAtOne 2
        (Multiplicative.ofAdd (1, 0, 0) * Multiplicative.ofAdd (0, 0, 1)) ≠
      heisenbergInclAtOne 2 (Multiplicative.ofAdd (1, 0, 0)) *
        heisenbergInclAtOne 2 (Multiplicative.ofAdd (0, 0, 1)) := by
  intro h
  have hz := congrArg HeisenbergGroup.z h
  revert hz
  decide

/-- **Erratum 1 (part 1b, structural obstruction)**: for every prime `p`, there is no injective
group homomorphism from `(ZMod p)³` into `ModHeisenberg (p ^ 1)`, because both finite groups have
order `p ^ 3` while `(ZMod p)³` is abelian and `ModHeisenberg (p ^ 1)` is non-abelian. -/
theorem not_exists_injective_hom_zmod_cube_to_modHeisenberg {p : ℕ} (hp : p.Prime) :
    ¬ ∃ φ : Multiplicative (ZMod p × ZMod p × ZMod p) →* ModHeisenberg (p ^ 1),
      Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
  have hcard1 : Nat.card (Multiplicative (ZMod p × ZMod p × ZMod p)) = p ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  have hcard2 : Nat.card (ModHeisenberg (p ^ 1)) = p ^ 3 := by
    rw [card_modHeisenberg, pow_one]
  have hcard_range : Nat.card φ.range = p ^ 3 := by
    rw [Nat.card_congr (φ.ofInjective hφ).symm.toEquiv, hcard1]
  have hmul : Nat.card φ.range * φ.range.index = Nat.card (ModHeisenberg (p ^ 1)) :=
    Subgroup.card_mul_index φ.range
  rw [hcard_range, hcard2] at hmul
  have hidx1 : φ.range.index = 1 := by
    have hmul' : p ^ 3 * φ.range.index = p ^ 3 * 1 := by simpa using hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) hmul'
  have htop : φ.range = ⊤ := Subgroup.index_eq_one.mp hidx1
  have ha : mkVec (1 : ZMod (p ^ 1)) 0 0 ∈ φ.range := htop ▸ Subgroup.mem_top _
  have hb : mkVec (0 : ZMod (p ^ 1)) 0 1 ∈ φ.range := htop ▸ Subgroup.mem_top _
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have hcomm : mkVec (1 : ZMod (p ^ 1)) 0 0 * mkVec 0 0 1 =
      mkVec (0 : ZMod (p ^ 1)) 0 1 * mkVec 1 0 0 := by
    rw [← hu, ← hv, ← map_mul, ← map_mul, mul_comm u v]
  have hz := congrArg HeisenbergGroup.z hcomm
  change (0 : ZMod (p ^ 1)) + 0 + 1 * 1 = 0 + 0 + 0 * 0 at hz
  simp only [zero_add, mul_one, mul_zero, add_zero] at hz
  exact one_ne_zero_zmod_of_one_lt (by simpa using hp.one_lt) hz

/-- **Erratum 1 (part 1b, non-existence of short exact sequence at `n = 1`)**: for every prime
`p`, there is no `GroupExtension` of `ModHeisenberg (p ^ (1 - 1))` by `(ZMod p)³` with middle
group `ModHeisenberg (p ^ 1)`. -/
theorem not_exists_groupExtension_at_one {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (GroupExtension (Multiplicative (ZMod p × ZMod p × ZMod p))
      (ModHeisenberg (p ^ 1)) (ModHeisenberg (p ^ (1 - 1)))) := by
  rintro ⟨E⟩
  exact not_exists_injective_hom_zmod_cube_to_modHeisenberg hp ⟨E.inl, E.inl_injective⟩

/-- **Erratum 1 (part 1b, concrete witness at `p = 2, n = 1`)**: specialization of
`not_exists_groupExtension_at_one` to `p = 2, n = 1`. -/
theorem not_exists_groupExtension_at_two_one :
    ¬ Nonempty (GroupExtension (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))
      (ModHeisenberg (2 ^ 1)) (ModHeisenberg (2 ^ (1 - 1)))) :=
  not_exists_groupExtension_at_one Nat.prime_two

/-- At `n = 1`, `heisenbergProj p 1` has kernel `⊤`, which is isomorphic to `ModHeisenberg p`
(non-abelian) rather than `(ZMod p)³`. -/
theorem ker_heisenbergProj_at_one (p : ℕ) :
    (heisenbergProj p 1).ker = ⊤ := by
  ext b
  have : Subsingleton (ZMod (p ^ (1 - 1))) := by rw [Nat.sub_self, pow_zero]; infer_instance
  simp only [MonoidHom.mem_ker, heisenbergProj_apply, Subgroup.mem_top, iff_true]
  exact HeisenbergGroup.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **Sharp repair of Lemma `short`**: for any prime `p` and `n ≥ 1`, a `GroupExtension` of
`ModHeisenberg (p ^ (n - 1))` by `(ZMod p)³` with middle group `ModHeisenberg (p ^ n)` exists
if and only if `2 ≤ n`. -/
theorem heisenbergExtension_iff_two_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nonempty (GroupExtension (Multiplicative (ZMod p × ZMod p × ZMod p))
      (ModHeisenberg (p ^ n)) (ModHeisenberg (p ^ (n - 1)))) ↔ 2 ≤ n := by
  constructor
  · intro hex
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact not_exists_groupExtension_at_one hp hex
  · intro hn2
    exact ⟨heisenbergExtension hp hn2⟩

end Erratum1

section Erratum2

/-- The `p`-adic valuation exponent `ν(h) = min(k₁, k₃)` of an element `h : ModHeisenberg (p ^ n)`,
matching `zmodPartK` (`n` on `0` components). -/
def errataNu {p n : ℕ} (h : ModHeisenberg (p ^ n)) : ℕ :=
  min (zmodPartK h.x) (zmodPartK h.y)

/-- Definitional expansion of `errataNu`. -/
theorem errataNu_def {p n : ℕ} (h : ModHeisenberg (p ^ n)) :
    errataNu h = min (zmodPartK h.x) (zmodPartK h.y) := rfl

/-- For a non-central element `h : ModHeisenberg (p ^ n)`, `errataNu h < n`. -/
theorem errataNu_lt {p n : ℕ} (hp : p.Prime) {h : ModHeisenberg (p ^ n)}
    (hnc : h ∉ center (ModHeisenberg (p ^ n))) : errataNu h < n := by
  rw [mem_center_iff, not_and_or] at hnc
  rcases hnc with hx | hy
  · exact lt_of_le_of_lt (min_le_left _ _) (zmodPartK_lt hp hx)
  · exact lt_of_le_of_lt (min_le_right _ _) (zmodPartK_lt hp hy)

/-- The canonical projection `ModHeisenberg (p ^ n) →* ModHeisenberg (p ^ (n - errataNu h))`
inducing `a ↦ {a}_h` in Lemma `surjective`. -/
def errataBraceProj {p n : ℕ} (h : ModHeisenberg (p ^ n)) :
    ModHeisenberg (p ^ n) →* ModHeisenberg (p ^ (n - errataNu h)) :=
  HeisenbergGroup.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h))) _)

/-- Componentwise expansion of `errataBraceProj`. -/
@[simp, grind =]
theorem errataBraceProj_apply {p n : ℕ} (h a : ModHeisenberg (p ^ n)) :
    errataBraceProj h a =
      ⟨ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h))) _ a.x,
       ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h))) _ a.y,
       ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h))) _ a.z⟩ :=
  HeisenbergGroup.map_apply _ a

private lemma zmodPartR_unique_zero {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {u : ZMod (p ^ n)} (hu : u ≠ 0) {r₀ : ℕ} (hr₀_lt : r₀ < p ^ n) (hr₀ : ¬ p ∣ r₀)
    (heq : u = (r₀ : ZMod (p ^ n))) :
    zmodPartR u = r₀ := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hk0 : zmodPartK u = 0 :=
    zmodPartK_unique hp hu hn hr₀ (by simpa using heq)
  have hfac := zmod_factored hp u
  rw [hk0, pow_zero, mul_one] at hfac
  have hv := congrArg ZMod.val (hfac.symm.trans heq)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (zmodPartR_lt hp hu),
    ZMod.val_natCast, Nat.mod_eq_of_lt hr₀_lt] at hv
  exact hv

private lemma zmod_castHom_pow_mul_zero {p n ν : ℕ} (hp : p.Prime) (c : ℕ) :
    ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n ν)) (ZMod (p ^ (n - ν)))
      ((c : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - ν)) = 0 := by
  have : NeZero (p ^ (n - ν)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hcast : ((c * p ^ (n - ν) : ℕ) : ZMod (p ^ n)) =
      (c : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - ν) := by
    push_cast; rfl
  rw [← hcast, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]

private lemma lift_diff_div_pow {p n ν : ℕ} (hp : p.Prime) (hν : ν ≤ n)
    {u : ZMod (p ^ n)}
    (hu : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n ν)) (ZMod (p ^ (n - ν))) u = 0) :
    ∃ r' : ℕ, r' < p ^ ν ∧ u = (r' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - ν) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - ν)) := ⟨(pow_pos hp.pos (n - ν)).ne'⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hu
  obtain ⟨r', hr'⟩ := hu
  have hpow : p ^ (n - ν) * p ^ ν = p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hν]
  have hlt : r' < p ^ ν := by
    have hlt_u : u.val < p ^ n := ZMod.val_lt u
    rw [hr', ← hpow] at hlt_u
    exact Nat.lt_of_mul_lt_mul_left hlt_u
  refine ⟨r', hlt, ?_⟩
  have hu_eq := u.natCast_zmod_val
  rw [hr', mul_comm, Nat.cast_mul, Nat.cast_pow] at hu_eq
  exact hu_eq.symm

private lemma mkVec_mul_pow_mem_centralizer {p n : ℕ} (hp : p.Prime)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (r₁' r₃' : ℕ) :
    mkVec ((r₁' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) 0
        ((r₃' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) ∈
      centralizer ({h} : Set (ModHeisenberg (p ^ n))) := by
  have hnu_lt : errataNu h < n := errataNu_lt hp hnc
  have hzero_pn : (p : ZMod (p ^ n)) ^ n = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hmul_zero : ∀ u : ZMod (p ^ n), errataNu h ≤ zmodPartK u →
      u * (p : ZMod (p ^ n)) ^ (n - errataNu h) = 0 := by
    intro u hle
    rw [zmod_factored hp u, mul_assoc, ← pow_add,
      show zmodPartK u + (n - errataNu h) = n + (zmodPartK u - errataNu h) by omega,
      pow_add, hzero_pn, zero_mul, mul_zero]
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
  change h.x * ((r₃' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) -
    h.y * ((r₁' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) = 0
  have hx0 : h.x * (p : ZMod (p ^ n)) ^ (n - errataNu h) = 0 :=
    hmul_zero h.x (min_le_left _ _)
  have hy0 : h.y * (p : ZMod (p ^ n)) ^ (n - errataNu h) = 0 :=
    hmul_zero h.y (min_le_right _ _)
  have h1 : h.x * ((r₃' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) = 0 := by
    calc h.x * ((r₃' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h))
        = (r₃' : ZMod (p ^ n)) * (h.x * (p : ZMod (p ^ n)) ^ (n - errataNu h)) := by ring
      _ = 0 := by rw [hx0, mul_zero]
  have h2 : h.y * ((r₁' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) = 0 := by
    calc h.y * ((r₁' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h))
        = (r₁' : ZMod (p ^ n)) * (h.y * (p : ZMod (p ^ n)) ^ (n - errataNu h)) := by ring
      _ = 0 := by rw [hy0, mul_zero]
  rw [h1, h2, sub_zero]

private lemma betaEquiv_extract_coeffs {p n : ℕ} (hp : p.Prime)
    {h x y : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (hxy : errataBraceProj h x * (errataBraceProj h y)⁻¹ ∈
      center (ModHeisenberg (p ^ (n - errataNu h)))) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ errataNu h ∧ r₃' < p ^ errataNu h ∧
      x.x = y.x + (r₁' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h) ∧
      x.y = y.y + (r₃' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h) := by
  have hnu_lt : errataNu h < n := errataNu_lt hp hnc
  rw [mem_center_iff] at hxy
  simp only [errataBraceProj, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
    HeisenbergGroup.inv_y, HeisenbergGroup.map_apply] at hxy
  have hdx : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h)))
      (ZMod (p ^ (n - errataNu h))) (x.x - y.x) = 0 := by
    rw [map_sub, sub_eq_add_neg]
    exact hxy.1
  have hdy : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h)))
      (ZMod (p ^ (n - errataNu h))) (x.y - y.y) = 0 := by
    rw [map_sub, sub_eq_add_neg]
    exact hxy.2
  obtain ⟨r₁', hr₁', hux⟩ := lift_diff_div_pow hp hnu_lt.le hdx
  obtain ⟨r₃', hr₃', huy⟩ := lift_diff_div_pow hp hnu_lt.le hdy
  refine ⟨r₁', r₃', hr₁', hr₃', ?_, ?_⟩
  · exact eq_add_of_sub_eq' hux
  · exact eq_add_of_sub_eq' huy

/-- **Erratum 2 (general `p = 2` obstruction)**: for any `m ≥ 1`, `n ≥ m`, and odd integers
`r₁', r₃'`, the power `(mkVec r₁' 0 r₃') ^ (2 ^ m)` in `ModHeisenberg (2 ^ n)` has middle
coordinate `C(2 ^ m, 2) * r₁' * r₃'` not divisible by `2 ^ m`, so it never lies in the kernel of
the mod-`2 ^ m` reduction. -/
theorem betaEquiv_pow_two_not_mem_ker {m n r₁' r₃' : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hr₁ : ¬ 2 ∣ r₁') (hr₃ : ¬ 2 ∣ r₃') :
    HeisenbergGroup.map (ZMod.castHom (Nat.pow_dvd_pow 2 hmn) (ZMod (2 ^ m)))
      ((mkVec (r₁' : ZMod (2 ^ n)) 0 (r₃' : ZMod (2 ^ n))) ^ (2 ^ m)) ≠ 1 := by
  intro heq
  have hz := congrArg HeisenbergGroup.z heq
  simp only [HeisenbergGroup.map_apply, pow_eq_mkVec, HeisenbergGroup.one_z, mul_zero,
    zero_add] at hz
  change ZMod.castHom (Nat.pow_dvd_pow 2 hmn) (ZMod (2 ^ m))
    (((2 ^ m).choose 2 : ZMod (2 ^ n)) *
      ((r₁' : ZMod (2 ^ n)) * (r₃' : ZMod (2 ^ n)))) = 0 at hz
  rw [← Nat.cast_mul, ← Nat.cast_mul, map_natCast] at hz
  have : NeZero (2 ^ m) := ⟨(pow_pos (by omega : 0 < 2) m).ne'⟩
  rw [ZMod.natCast_eq_zero_iff] at hz
  have hchoose : (2 ^ m).choose 2 = 2 ^ (m - 1) * (2 ^ m - 1) := by
    rw [Nat.choose_two_right]
    have hpow : 2 ^ m = 2 ^ (m - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpow]
    calc 2 ^ (m - 1) * 2 * (2 ^ (m - 1) * 2 - 1) / 2
        = 2 * (2 ^ (m - 1) * (2 ^ (m - 1) * 2 - 1)) / 2 := by ring_nf
      _ = 2 ^ (m - 1) * (2 ^ (m - 1) * 2 - 1) := Nat.mul_div_cancel_left _ (by omega)
  have hdvd : 2 ^ (m - 1) * 2 ∣ 2 ^ (m - 1) * ((2 ^ m - 1) * (r₁' * r₃')) := by
    have h2 : 2 ^ m = 2 ^ (m - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [← h2]
    simpa only [hchoose, mul_assoc] using hz
  have h2dvd : 2 ∣ (2 ^ m - 1) * (r₁' * r₃') :=
    (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < 2) (m - 1))).mp hdvd
  have hodd_sub : ¬ 2 ∣ (2 ^ m - 1) := by
    have hpow2 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    intro h
    obtain ⟨a, ha⟩ := hpow2
    obtain ⟨b, hb⟩ := h
    omega
  rcases Nat.prime_two.dvd_mul.mp h2dvd with hL | hR
  · exact hodd_sub hL
  · rcases Nat.prime_two.dvd_mul.mp hR with h1 | h3
    · exact hr₁ h1
    · exact hr₃ h3

/-- **Erratum 2 (concrete counterexample to Lemma `l:BetaEquiv` at `p = 2, n = 2`)**:
for `h = mkVec 2 0 0 : ModHeisenberg (2 ^ 2)`, `x = mkVec 2 0 2 ∈ C(h)`, and `y = 1 ∈ C(h)`,
we have `α(x) = α(y)` in `ModHeisenberg 2`, yet no `0 ≤ r₁', r₃' < 2` gives
`(mkVec r₁' 0 r₃') ^ 2 ∈ C(h) ∩ ker α` with `x ~ y * (mkVec r₁' 0 r₃') ^ 2`. -/
theorem betaEquiv_false_at_prime_two :
    let h : ModHeisenberg (2 ^ 2) := mkVec 2 0 0
    let x : ModHeisenberg (2 ^ 2) := mkVec 2 0 2
    let y : ModHeisenberg (2 ^ 2) := 1
    let red : ModHeisenberg (2 ^ 2) →* ModHeisenberg (2 ^ 1) :=
      HeisenbergGroup.map (ZMod.castHom (by norm_num : 2 ^ 1 ∣ 2 ^ 2) (ZMod (2 ^ 1)))
    h ∉ center (ModHeisenberg (2 ^ 2)) ∧
      errataNu h = 1 ∧
      x ∈ centralizer ({h} : Set (ModHeisenberg (2 ^ 2))) ∧
      y ∈ centralizer ({h} : Set (ModHeisenberg (2 ^ 2))) ∧
      red x * (red y)⁻¹ ∈ center (ModHeisenberg (2 ^ 1)) ∧
      ¬ ∃ r₁' r₃' : ℕ, r₁' < 2 ∧ r₃' < 2 ∧
        let g := (mkVec (r₁' : ZMod (2 ^ 2)) 0 (r₃' : ZMod (2 ^ 2))) ^ 2
        g ∈ centralizer ({h} : Set (ModHeisenberg (2 ^ 2))) ∧
          red g = 1 ∧
          x * (y * g)⁻¹ ∈ center (ModHeisenberg (2 ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_center_iff]
    decide
  · have h2k : zmodPartK (2 : ZMod (2 ^ 2)) = 1 :=
      zmodPartK_unique Nat.prime_two (by decide) (r₀ := 1) (k₀ := 1)
        (by omega) (by decide) (by decide)
    have h0k : zmodPartK (0 : ZMod (2 ^ 2)) = 2 := (zmodPartK_eq_n_iff Nat.prime_two).mpr rfl
    simp only [errataNu, h2k, h0k]
    decide
  · rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
    decide
  · exact one_mem _
  · rw [mem_center_iff]
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, HeisenbergGroup.map_apply, HeisenbergGroup.one_x,
      HeisenbergGroup.one_y, map_zero, neg_zero, add_zero]
    have hcast2 : ZMod.castHom (by norm_num : 2 ^ 1 ∣ 2 ^ 2) (ZMod (2 ^ 1)) (2 : ℕ) = 0 := by
      rw [map_natCast]
      decide
    exact ⟨hcast2, hcast2⟩
  · rintro ⟨r₁', r₃', hr₁, hr₃, _, hker, hequiv⟩
    rw [mem_center_iff] at hequiv
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, HeisenbergGroup.one_x, HeisenbergGroup.one_y, zero_add,
      pow_eq_mkVec] at hequiv
    have hx_eq : r₁' = 1 := by
      have hx := hequiv.1
      interval_cases r₁'
      · exact absurd hx (by decide)
      · rfl
    have hy_eq : r₃' = 1 := by
      have hy := hequiv.2
      interval_cases r₃'
      · exact absurd hy (by decide)
      · rfl
    subst hx_eq; subst hy_eq
    exact betaEquiv_pow_two_not_mem_ker (m := 1) (n := 2) (r₁' := 1) (r₃' := 1)
      le_rfl (by omega) (by decide) (by decide) hker

/-- **Erratum 2 (general failure at `p = 2` for all `n ≥ 2` and `1 ≤ ν < n`)**:
Lemma `l:BetaEquiv` fails at `p = 2` across all `n ≥ 2` and all degenerate valuations
`1 ≤ ν < n`. -/
theorem betaEquiv_false_at_prime_two_general {n ν : ℕ} (hν1 : 1 ≤ ν) (hνn : ν < n) :
    let h : ModHeisenberg (2 ^ n) := mkVec ((2 ^ ν : ℕ) : ZMod (2 ^ n)) 0 0
    let x : ModHeisenberg (2 ^ n) :=
      mkVec ((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n)) 0 ((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n))
    let y : ModHeisenberg (2 ^ n) := 1
    let red : ModHeisenberg (2 ^ n) →* ModHeisenberg (2 ^ (n - ν)) :=
      HeisenbergGroup.map (ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.sub_le n ν)) _)
    h ∉ center (ModHeisenberg (2 ^ n)) ∧
      x ∈ centralizer ({h} : Set (ModHeisenberg (2 ^ n))) ∧
      y ∈ centralizer ({h} : Set (ModHeisenberg (2 ^ n))) ∧
      red x * (red y)⁻¹ ∈ center (ModHeisenberg (2 ^ (n - ν))) ∧
      ¬ ∃ r₁' r₃' : ℕ, r₁' < 2 ^ ν ∧ r₃' < 2 ^ ν ∧
        let g := (mkVec (r₁' : ZMod (2 ^ n)) 0 (r₃' : ZMod (2 ^ n))) ^ (2 ^ (n - ν))
        g ∈ centralizer ({h} : Set (ModHeisenberg (2 ^ n))) ∧
          red g = 1 ∧
          x * (y * g)⁻¹ ∈ center (ModHeisenberg (2 ^ n)) := by
  have : NeZero (2 ^ n) := ⟨(pow_pos (by omega : 0 < 2) n).ne'⟩
  have hpow : 2 ^ ν * 2 ^ (n - ν) = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hνn.le]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_center_iff]
    intro hxy
    have hx := hxy.1
    change ((2 ^ ν : ℕ) : ZMod (2 ^ n)) = 0 at hx
    rw [ZMod.natCast_eq_zero_iff] at hx
    have hle := Nat.le_of_dvd (pow_pos (by omega : 0 < 2) ν) hx
    have hlt : 2 ^ ν < 2 ^ n := Nat.pow_lt_pow_right (by omega) hνn
    omega
  · rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
    change ((2 ^ ν : ℕ) : ZMod (2 ^ n)) * ((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n)) - 0 * _ = 0
    rw [zero_mul, sub_zero, ← Nat.cast_mul, hpow, ZMod.natCast_self]
  · exact one_mem _
  · rw [mem_center_iff]
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, HeisenbergGroup.one_x, HeisenbergGroup.one_y, map_one,
      HeisenbergGroup.map_apply, neg_zero, add_zero]
    have hc : ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.sub_le n ν)) (ZMod (2 ^ (n - ν)))
        ((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n)) = 0 := by
      rw [map_natCast, ZMod.natCast_self]
    exact ⟨hc, hc⟩
  · rintro ⟨r₁', r₃', hr₁, hr₃, _, hker, hequiv⟩
    rw [mem_center_iff] at hequiv
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, HeisenbergGroup.one_x, HeisenbergGroup.one_y, zero_add,
      pow_eq_mkVec] at hequiv
    have hcoeff : ∀ r' : ℕ, r' < 2 ^ ν →
        ((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n)) +
          -(((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n)) * (r' : ZMod (2 ^ n))) = 0 →
        r' = 1 := by
      intro r' hr' hsum
      have heq : ((2 ^ (n - ν) * r' : ℕ) : ZMod (2 ^ n)) =
          ((2 ^ (n - ν) : ℕ) : ZMod (2 ^ n)) := by
        push_cast
        exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hsum)).symm
      rcases eq_or_ne r' 0 with rfl | hrpos
      · rw [mul_zero, Nat.cast_zero, eq_comm, ZMod.natCast_eq_zero_iff] at heq
        have hle := Nat.le_of_dvd (pow_pos (by omega : 0 < 2) (n - ν)) heq
        have hlt : 2 ^ (n - ν) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      · have h1le : 1 ≤ r' := Nat.pos_of_ne_zero hrpos
        have hdiff_lt : 2 ^ (n - ν) * (r' - 1) < 2 ^ n := by
          calc 2 ^ (n - ν) * (r' - 1)
              < 2 ^ (n - ν) * 2 ^ ν :=
                Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by omega : 0 < 2) _)
            _ = 2 ^ n := by rw [mul_comm, hpow]
        have hdvd : 2 ^ n ∣ 2 ^ (n - ν) * (r' - 1) := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.mul_sub_left_distrib, mul_one,
            Nat.cast_sub (Nat.le_mul_of_pos_right _ h1le), heq, sub_self]
        have hzero : 2 ^ (n - ν) * (r' - 1) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiff_lt
        have hr0 : r' - 1 = 0 :=
          (Nat.mul_eq_zero.mp hzero).resolve_left (pow_pos (by omega : 0 < 2) _).ne'
        omega
    have hr₁_eq : r₁' = 1 := hcoeff r₁' hr₁ (by simpa [Nat.cast_pow] using hequiv.1)
    have hr₃_eq : r₃' = 1 := hcoeff r₃' hr₃ (by simpa [Nat.cast_pow] using hequiv.2)
    subst hr₁_eq; subst hr₃_eq
    exact betaEquiv_pow_two_not_mem_ker (by omega) (Nat.sub_le n ν)
      (by decide) (by decide) hker

/-- **Sharp repair 1 of Lemma `l:BetaEquiv` (all primes, dropping `∈ ker α`)**:
for any prime `p`, non-central `h`, and any `x, y : ModHeisenberg (p ^ n)` (in particular
`x, y ∈ C(h)`) with `errataBraceProj h x ~ errataBraceProj h y`, there exist
`0 ≤ r₁', r₃' < p ^ (errataNu h)` such that `g := (mkVec r₁' 0 r₃') ^ (p ^ (n - errataNu h))`
satisfies `g ∈ C(h)` and `x ~ y * g`. -/
theorem betaEquiv_repair_drop_ker {p n : ℕ} (hp : p.Prime)
    {h x y : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (hxy : errataBraceProj h x * (errataBraceProj h y)⁻¹ ∈
      center (ModHeisenberg (p ^ (n - errataNu h)))) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ errataNu h ∧ r₃' < p ^ errataNu h ∧
      let g := (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ (p ^ (n - errataNu h))
      g ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) ∧
        x * (y * g)⁻¹ ∈ center (ModHeisenberg (p ^ n)) := by
  obtain ⟨r₁', r₃', hr₁', hr₃', hx_eq, hy_eq⟩ := betaEquiv_extract_coeffs hp hnc hxy
  refine ⟨r₁', r₃', hr₁', hr₃', ?_, ?_⟩
  · have hg' := mkVec_mul_pow_mem_centralizer hp hnc r₁' r₃'
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hg' ⊢
    simpa only [pow_eq_mkVec, Nat.cast_pow, mul_comm ((p : ZMod (p ^ n)) ^ (n - errataNu h))]
      using hg'
  · rw [mem_center_iff]
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, pow_eq_mkVec, Nat.cast_pow]
    refine ⟨?_, ?_⟩
    · rw [hx_eq, mul_comm ((p : ZMod (p ^ n)) ^ (n - errataNu h))]; ring
    · rw [hy_eq, mul_comm ((p : ZMod (p ^ n)) ^ (n - errataNu h))]; ring

/-- **Sharp repair 2 of Lemma `l:BetaEquiv` (all primes, using `mkVec (r₁' * p^{n-ν}) 0 ...`)**:
for any prime `p`, non-central `h`, and any `x, y : ModHeisenberg (p ^ n)` (in particular
`x, y ∈ C(h)`) with `errataBraceProj h x ~ errataBraceProj h y`, the element
`g := mkVec (r₁' * p^{n-ν}) 0 (r₃' * p^{n-ν})` satisfies
`g ∈ C(h) ∩ ker (errataBraceProj h)` and `x ~ y * g`. -/
theorem betaEquiv_repair_mkVec {p n : ℕ} (hp : p.Prime)
    {h x y : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (hxy : errataBraceProj h x * (errataBraceProj h y)⁻¹ ∈
      center (ModHeisenberg (p ^ (n - errataNu h)))) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ errataNu h ∧ r₃' < p ^ errataNu h ∧
      let g : ModHeisenberg (p ^ n) :=
        mkVec ((r₁' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h)) 0
          ((r₃' : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - errataNu h))
      g ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) ∧
        errataBraceProj h g = 1 ∧
        x * (y * g)⁻¹ ∈ center (ModHeisenberg (p ^ n)) := by
  obtain ⟨r₁', r₃', hr₁', hr₃', hx_eq, hy_eq⟩ := betaEquiv_extract_coeffs hp hnc hxy
  refine ⟨r₁', r₃', hr₁', hr₃', mkVec_mul_pow_mem_centralizer hp hnc r₁' r₃', ?_, ?_⟩
  · ext
    · simpa [errataBraceProj] using zmod_castHom_pow_mul_zero hp r₁'
    · simpa [errataBraceProj] using zmod_castHom_pow_mul_zero hp r₃'
    · simp [errataBraceProj]
  · rw [mem_center_iff]
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y]
    refine ⟨?_, ?_⟩
    · rw [hx_eq]; ring
    · rw [hy_eq]; ring

/-- **Sharp repair 3 of Lemma `l:BetaEquiv` (odd primes `p ≠ 2`)**: for every odd prime `p`,
non-central `h`, and any `x, y : ModHeisenberg (p ^ n)` (in particular `x, y ∈ C(h)`), the
kernel-lifting conclusion of Lemma `l:BetaEquiv` holds verbatim. -/
theorem betaEquiv_repair_odd_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {h x y : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (hxy : errataBraceProj h x * (errataBraceProj h y)⁻¹ ∈
      center (ModHeisenberg (p ^ (n - errataNu h)))) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ errataNu h ∧ r₃' < p ^ errataNu h ∧
      let g := (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ (p ^ (n - errataNu h))
      g ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) ∧
        errataBraceProj h g = 1 ∧
        x * (y * g)⁻¹ ∈ center (ModHeisenberg (p ^ n)) := by
  obtain ⟨r₁', r₃', hr₁', hr₃', hgC, hequiv⟩ := betaEquiv_repair_drop_ker hp hnc hxy
  refine ⟨r₁', r₃', hr₁', hr₃', hgC, ?_, hequiv⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpm_odd : p ^ (n - errataNu h) % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd, one_pow, Nat.one_mod]
  have hdvd_choose : p ^ (n - errataNu h) ∣ (p ^ (n - errataNu h)).choose 2 := by
    rw [Nat.choose_two_right]
    obtain ⟨t, ht⟩ : ∃ t, p ^ (n - errataNu h) - 1 = 2 * t :=
      ⟨(p ^ (n - errataNu h) - 1) / 2, by omega⟩
    rw [ht]
    refine ⟨t, ?_⟩
    calc p ^ (n - errataNu h) * (2 * t) / 2
        = 2 * (p ^ (n - errataNu h) * t) / 2 := by ring_nf
      _ = p ^ (n - errataNu h) * t := Nat.mul_div_cancel_left _ (by omega)
  have hz_cast : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (errataNu h)))
      (ZMod (p ^ (n - errataNu h)))
      (((p ^ (n - errataNu h)).choose 2 : ZMod (p ^ n)) *
        ((r₁' : ZMod (p ^ n)) * (r₃' : ZMod (p ^ n)))) = 0 := by
    have : NeZero (p ^ (n - errataNu h)) := ⟨(pow_pos hp.pos _).ne'⟩
    rw [← Nat.cast_mul, ← Nat.cast_mul, map_natCast]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hdvd_choose, zero_mul]
  ext
  · simpa [errataBraceProj, pow_eq_mkVec, mul_comm] using
      zmod_castHom_pow_mul_zero (n := n) (ν := errataNu h) hp r₁'
  · simpa [errataBraceProj, pow_eq_mkVec, mul_comm] using
      zmod_castHom_pow_mul_zero (n := n) (ν := errataNu h) hp r₃'
  · simpa [errataBraceProj, pow_eq_mkVec] using hz_cast

end Erratum2

section Erratum3

private lemma proof_r2_card_P :
    let h₁ : ModHeisenberg (3 ^ 2) := mkVec 1 0 1
    let h₂ : ModHeisenberg (3 ^ 2) := mkVec 1 0 4
    let H : Subgroup (ModHeisenberg (3 ^ 2)) := Subgroup.closure {h₁, h₂}
    Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 3 2)
      (H : Set (ModHeisenberg (3 ^ 2)))) = 243 := by
  intro h₁ h₂ H
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hP := card_pseudocentralizer_heisenbergProj hp3 (by omega) H
  have hq1 : heisenbergProj 3 2 h₁ = mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1 := by
    rw [heisenbergProj_apply]
    ext <;> simp [h₁]
  have hq2 : heisenbergProj 3 2 h₂ = mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1 := by
    rw [heisenbergProj_apply]
    ext <;> simp only [h₂, ZMod.castHom_apply] <;> decide
  have hmap_eq : (H.map (heisenbergProj 3 2) : Set (ModHeisenberg (3 ^ (2 - 1)))) =
      (Subgroup.closure {mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1} :
        Set (ModHeisenberg (3 ^ (2 - 1)))) := by
    change ((Subgroup.closure {h₁, h₂}).map (heisenbergProj 3 2) :
      Set (ModHeisenberg (3 ^ (2 - 1)))) = _
    rw [MonoidHom.map_closure]
    have himg : heisenbergProj 3 2 '' ({h₁, h₂} : Set (ModHeisenberg (3 ^ 2))) =
        {mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1} := by
      ext y
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · exact hq1
        · exact hq2
      · rintro rfl
        exact ⟨h₁, Or.inl rfl, hq1⟩
    rw [himg]
  have hCeq : centralizer (H.map (heisenbergProj 3 2) : Set (ModHeisenberg (3 ^ (2 - 1)))) =
      centralizer ({mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1} : Set (ModHeisenberg (3 ^ (2 - 1)))) := by
    rw [hmap_eq, Subgroup.centralizer_closure]
  have hCq : Nat.card ↥(centralizer ({mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1} :
      Set (ModHeisenberg (3 ^ (2 - 1))))) = 9 := by
    have hbij : ↥(centralizer ({mkVec (1 : ZMod (3 ^ (2 - 1))) 0 1} :
        Set (ModHeisenberg (3 ^ (2 - 1))))) ≃ ZMod 3 × ZMod 3 :=
      { toFun := fun ⟨g, _⟩ ↦ (g.x, g.z)
        invFun := fun xz ↦ ⟨mkVec xz.1 xz.2 xz.1, by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change (1 : ZMod 3) * xz.1 - 1 * xz.1 = 0
          ring⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hg
          have hg' : (1 : ZMod 3) * g.y - 1 * g.x = 0 := hg
          have hy_eq : g.y = g.x := by linear_combination hg'
          exact Subtype.ext (HeisenbergGroup.ext rfl hy_eq.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, Nat.card_prod, Nat.card_zmod]
  rw [hP, hCeq, hCq]
  norm_num

private lemma proof_r2_card_C :
    let h₁ : ModHeisenberg (3 ^ 2) := mkVec 1 0 1
    let h₂ : ModHeisenberg (3 ^ 2) := mkVec 1 0 4
    let H : Subgroup (ModHeisenberg (3 ^ 2)) := Subgroup.closure {h₁, h₂}
    Nat.card ↥(centralizer (H : Set (ModHeisenberg (3 ^ 2)))) = 27 := by
  intro h₁ h₂ H
  have hCeq : centralizer (H : Set (ModHeisenberg (3 ^ 2))) =
      centralizer ({h₁, h₂} : Set (ModHeisenberg (3 ^ 2))) := Subgroup.centralizer_closure _
  rw [hCeq]
  have hmem_iff : ∀ g : ModHeisenberg (3 ^ 2),
      g ∈ centralizer ({h₁, h₂} : Set (ModHeisenberg (3 ^ 2))) ↔
        g.y = g.x ∧ 3 ∣ g.x.val := by
    intro g
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hg
      have hg1 : g ∈ centralizer ({h₁} : Set (ModHeisenberg (3 ^ 2))) :=
        fun a ha ↦ hg a (by rw [Set.mem_singleton_iff.mp ha]; exact Set.mem_insert h₁ _)
      have hg2 : g ∈ centralizer ({h₂} : Set (ModHeisenberg (3 ^ 2))) :=
        fun a ha ↦ hg a (by rw [Set.mem_singleton_iff.mp ha]; exact Set.mem_insert_of_mem _ rfl)
      rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hg1 hg2
      have h1' : (1 : ZMod 9) * g.y - 1 * g.x = 0 := hg1
      have h2' : (1 : ZMod 9) * g.y - 4 * g.x = 0 := hg2
      have hyx : g.y = g.x := by linear_combination h1'
      have h3x : (3 : ZMod 9) * g.x = 0 := by linear_combination h1' - h2'
      have h3val : ((3 * g.x.val : ℕ) : ZMod 9) = 0 := by
        push_cast; simpa using h3x
      rw [ZMod.natCast_eq_zero_iff] at h3val
      have hdvd9 : 3 * 3 ∣ 3 * g.x.val := h3val
      exact ⟨hyx, (Nat.mul_dvd_mul_iff_left (by omega : 0 < 3)).mp hdvd9⟩
    · rintro ⟨hyx, ⟨k, hk⟩⟩ a ha
      have h3x : (3 : ZMod 9) * g.x = 0 := by
        have hv := g.x.natCast_zmod_val
        rw [← hv, hk, Nat.cast_mul]
        calc (3 : ZMod 9) * ((3 : ZMod 9) * (k : ZMod 9))
            = ((9 : ℕ) : ZMod 9) * (k : ZMod 9) := by push_cast; ring
          _ = 0 := by rw [ZMod.natCast_self, zero_mul]
      rcases ha with rfl | rfl
      · change h₁ * g = g * h₁
        have hcom : g ∈ centralizer ({h₁} : Set (ModHeisenberg (3 ^ 2))) := by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change (1 : ZMod 9) * g.y - 1 * g.x = 0
          rw [hyx]; ring
        exact hcom h₁ rfl
      · change h₂ * g = g * h₂
        have hcom : g ∈ centralizer ({h₂} : Set (ModHeisenberg (3 ^ 2))) := by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change (1 : ZMod 9) * g.y - 4 * g.x = 0
          rw [hyx]
          linear_combination -h3x
        exact hcom h₂ rfl
  have hbij : ↥(centralizer ({h₁, h₂} : Set (ModHeisenberg (3 ^ 2)))) ≃ Fin 3 × ZMod 9 :=
    { toFun := fun ⟨g, hg⟩ ↦
        (⟨g.x.val / 3, Nat.div_lt_of_lt_mul (ZMod.val_lt g.x)⟩, g.z)
      invFun := fun kz ↦
        ⟨mkVec ((3 * kz.1.val : ℕ) : ZMod (3 ^ 2)) kz.2 ((3 * kz.1.val : ℕ) : ZMod (3 ^ 2)),
          (hmem_iff _).mpr ⟨rfl, by
            have hlt : 3 * kz.1.val < 9 := by omega
            change 3 ∣ ((3 * kz.1.val : ℕ) : ZMod 9).val
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            exact ⟨kz.1.val, rfl⟩⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        obtain ⟨hyx, hdvd⟩ := (hmem_iff g).mp hg
        have hx_val : ((3 * (g.x.val / 3) : ℕ) : ZMod (3 ^ 2)) = g.x := by
          rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
        exact Subtype.ext (HeisenbergGroup.ext hx_val (hx_val.trans hyx.symm) rfl)
      right_inv := fun ⟨k, z⟩ ↦ by
        ext
        · have hlt : 3 * k.val < 9 := by omega
          change ((3 * k.val : ℕ) : ZMod 9).val / 3 = k.val
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ (by omega)]
        · rfl }
  rw [Nat.card_congr hbij, Nat.card_prod, Nat.card_fin, Nat.card_zmod]

/-- **Erratum 3 (proof-only unit-claim counterexample in Case I of Theorems `main1`/`main`)**:
at `p = 3, n = 2`, `h₁ = mkVec 1 0 1` and `h₂ = mkVec 1 0 4` in `ModHeisenberg 9` are non-central,
non-commuting elements forming a special generating set `{h₁, h₂}` with `ν(h₁) = ν(h₂) = 0` and
`μ(h₁, h₂) = 0`, yet the paper's `r₂ = r₁₃ r₂₁ p^{k₁₃ + k₂₁ - k₁₁ - μ(2)} - r₁₁ r₂₃ p^{k₂₃ - μ(2)}`
evaluates to `-3`, which is not a unit in `ZMod 9`. Nonetheless `Theorem main1` remains true for
`H = ⟨h₁, h₂⟩`: `|P(H)| = 3 ^ 2 * |C(H)|`. -/
theorem proof_r2_not_unit_example :
    let h₁ : ModHeisenberg (3 ^ 2) := mkVec 1 0 1
    let h₂ : ModHeisenberg (3 ^ 2) := mkVec 1 0 4
    let H : Subgroup (ModHeisenberg (3 ^ 2)) := Subgroup.closure {h₁, h₂}
    let P := Subgroup.pseudocentralizer (heisenbergProj 3 2) (H : Set (ModHeisenberg (3 ^ 2)))
    h₁ ∉ center (ModHeisenberg (3 ^ 2)) ∧
      h₂ ∉ center (ModHeisenberg (3 ^ 2)) ∧
      ¬ Commute h₁ h₂ ∧
      (∀ w : ℕ, h₂ * (h₁ ^ w)⁻¹ ∉ center (ModHeisenberg (3 ^ 2))) ∧
      errataNu h₁ = 0 ∧
      errataNu h₂ = 0 ∧
      min (zmodPartK h₁.y + zmodPartK h₂.x) (zmodPartK h₁.x + zmodPartK h₂.y) -
        min (errataNu h₁) (errataNu h₂) = 0 ∧
      (let r₂ : ZMod (3 ^ 2) :=
        (zmodPartR h₁.y : ZMod (3 ^ 2)) * (zmodPartR h₂.x : ZMod (3 ^ 2)) *
          3 ^ (zmodPartK h₁.y + zmodPartK h₂.x - zmodPartK h₁.x - 0) -
        (zmodPartR h₁.x : ZMod (3 ^ 2)) * (zmodPartR h₂.y : ZMod (3 ^ 2)) *
          3 ^ (zmodPartK h₂.y - 0)
      r₂ = (-3 : ZMod (3 ^ 2)) ∧ ¬ IsUnit r₂) ∧
      Nat.card ↥P = 3 ^ 2 * Nat.card ↥(centralizer (H : Set (ModHeisenberg (3 ^ 2)))) := by
  intro h₁ h₂ H P
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h1k : zmodPartK (1 : ZMod (3 ^ 2)) = 0 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 0) (by omega) (by decide) (by decide)
  have h4k : zmodPartK (4 : ZMod (3 ^ 2)) = 0 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 4) (k₀ := 0) (by omega) (by decide) (by decide)
  have h1r : zmodPartR (1 : ZMod (3 ^ 2)) = 1 :=
    zmodPartR_unique_zero hp3 (by omega) (by decide) (by norm_num) (by decide) rfl
  have h4r : zmodPartR (4 : ZMod (3 ^ 2)) = 4 :=
    zmodPartR_unique_zero hp3 (by omega) (by decide) (by norm_num) (by decide) rfl
  have hnu1 : errataNu h₁ = 0 := by simp [errataNu, h₁, h1k]
  have hnu2 : errataNu h₂ = 0 := by simp [errataNu, h₂, h1k, h4k]
  have hnc1 : h₁ ∉ center (ModHeisenberg (3 ^ 2)) := by rw [mem_center_iff]; decide
  have hnc2 : h₂ ∉ center (ModHeisenberg (3 ^ 2)) := by rw [mem_center_iff]; decide
  have hnotcomm : ¬ Commute h₁ h₂ := by
    intro hcm
    have hz := congrArg HeisenbergGroup.z hcm
    change (0 : ZMod 9) + 0 + 1 * 4 = 0 + 0 + 1 * 1 at hz
    exact (by decide : (4 : ZMod 9) ≠ 1) (by simpa using hz)
  have hr₂_val :
      (zmodPartR h₁.y : ZMod (3 ^ 2)) * (zmodPartR h₂.x : ZMod (3 ^ 2)) *
        3 ^ (zmodPartK h₁.y + zmodPartK h₂.x - zmodPartK h₁.x - 0) -
      (zmodPartR h₁.x : ZMod (3 ^ 2)) * (zmodPartR h₂.y : ZMod (3 ^ 2)) *
        3 ^ (zmodPartK h₂.y - 0) = (-3 : ZMod (3 ^ 2)) := by
    simp only [h₁, h₂, h1r, h4r, h1k, h4k]
    decide
  refine ⟨hnc1, hnc2, hnotcomm, ?_, hnu1, hnu2, ?_, ⟨hr₂_val, ?_⟩, ?_⟩
  · intro w hmem
    rw [mem_center_iff] at hmem
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, pow_eq_mkVec] at hmem
    have h1w : (1 : ZMod (3 ^ 2)) + -((w : ZMod (3 ^ 2)) * 1) = 0 := hmem.1
    have h4w : (4 : ZMod (3 ^ 2)) + -((w : ZMod (3 ^ 2)) * 1) = 0 := hmem.2
    have h14 : (1 : ZMod (3 ^ 2)) = 4 := by linear_combination h1w - h4w
    exact (by decide : (1 : ZMod (3 ^ 2)) ≠ 4) h14
  · simp [h₁, h₂, h1k, h4k, hnu1, hnu2]
  · rintro ⟨u, hu⟩
    rw [hr₂_val] at hu
    have h3 : (u : ZMod (3 ^ 2)) * 3 = 0 := by
      rw [hu]
      decide
    have h3' : ((u : ZMod (3 ^ 2)) * ((u⁻¹ : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2))) * 3 = 0 := by
      calc ((u : ZMod (3 ^ 2)) * ((u⁻¹ : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2))) * 3
          = ((u : ZMod (3 ^ 2)) * 3) * ((u⁻¹ : (ZMod (3 ^ 2))ˣ) : ZMod (3 ^ 2)) := by ring
        _ = 0 := by rw [h3, zero_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h3'
    exact (by decide : (3 : ZMod (3 ^ 2)) ≠ 0) h3'
  · rw [proof_r2_card_P, proof_r2_card_C]
    norm_num

/-- **Erratum 3 (Case II `r̂₂` counterpart at `p = 3, n = 4`)**: in Case II of Theorem `main1`
(and Theorem `main`), `r̂₂` can likewise fail to be a unit in `ZMod (p ^ n)`. Here
`h₁ = mkVec 9 0 9` and `h₂ = (mkVec 1 0 4) ^ 9` in `ModHeisenberg 81` form a special generating
set with `h₂` supercommuting and commuting properly with `h₁` (`k([h₀, {}_ν h₁]|₂) = 1 < 2 = ν(h₁)`)
and `μ(h₁, h₂) = 2`, yet `r̂₂ = r₁₃ r''₂₁ - r₁₁ r''₂₃ = -3` is not a unit in `ZMod 81`. -/
theorem proof_rHat2_not_unit_example :
    let h₁ : ModHeisenberg (3 ^ 4) := mkVec 9 0 9
    let h₂ : ModHeisenberg (3 ^ 4) := (mkVec 1 0 4) ^ (3 ^ 2)
    h₁ ∉ center (ModHeisenberg (3 ^ 4)) ∧
      h₂ ∉ center (ModHeisenberg (3 ^ 4)) ∧
      Commute h₁ h₂ ∧
      (∀ w : ℕ, h₂ * (h₁ ^ w)⁻¹ ∉ center (ModHeisenberg (3 ^ 4))) ∧
      errataNu h₁ = 2 ∧
      errataNu h₂ = 2 ∧
      zmodPartK (paperComm (mkVec (1 : ZMod (3 ^ 4)) 0 4) (mkVec 1 0 1)).z < errataNu h₁ ∧
      (1 * 1 - 1 * 4 : ZMod (3 ^ 4)) = (-3 : ZMod (3 ^ 4)) ∧
      ¬ IsUnit ((-3 : ℤ) : ZMod (3 ^ 4)) := by
  intro h₁ h₂
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h9k : zmodPartK (9 : ZMod (3 ^ 4)) = 2 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 2) (by omega) (by decide) (by decide)
  have h36k : zmodPartK (36 : ZMod (3 ^ 4)) = 2 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 4) (k₀ := 2) (by omega) (by decide) (by decide)
  have h2_val : h₂ = mkVec 9 63 36 := by
    rw [show h₂ = (mkVec (1 : ZMod 81) 0 4) ^ 9 from rfl, pow_eq_mkVec]
    ext <;> decide
  have hprop_z : (paperComm (mkVec (1 : ZMod (3 ^ 4)) 0 4) (mkVec 1 0 1)).z =
      ((26 : ℕ) : ZMod (3 ^ 4)) * (3 : ZMod (3 ^ 4)) ^ 1 := by
    rw [paperComm_eq_mkVec]
    decide
  have hprop_k : zmodPartK (paperComm (mkVec (1 : ZMod (3 ^ 4)) 0 4) (mkVec 1 0 1)).z = 1 :=
    zmodPartK_unique hp3 (by rw [hprop_z]; decide) (r₀ := 26) (k₀ := 1)
      (by omega) (by decide) hprop_z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_center_iff]; decide
  · rw [h2_val, mem_center_iff]; decide
  · rw [h2_val]
    change mkVec 9 0 9 * mkVec 9 63 36 = mkVec 9 63 36 * mkVec 9 0 9
    ext <;> decide
  · intro w hmem
    rw [h2_val, mem_center_iff] at hmem
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, pow_eq_mkVec] at hmem
    have h1w : (9 : ZMod 81) + -((w : ZMod 81) * 9) = 0 := hmem.1
    have h4w : (36 : ZMod 81) + -((w : ZMod 81) * 9) = 0 := hmem.2
    have h936 : (9 : ZMod 81) = 36 := by linear_combination h1w - h4w
    exact (by decide : (9 : ZMod 81) ≠ 36) h936
  · simp [errataNu, h₁, h9k]
  · rw [h2_val]
    simp [errataNu, h9k, h36k]
  · rw [hprop_k]
    simp [errataNu, h₁, h9k]
  · decide
  · rintro ⟨u, hu⟩
    have h27 : (u : ZMod (3 ^ 4)) * 27 = 0 := by
      rw [hu]
      decide
    have h27' : ((u : ZMod (3 ^ 4)) * ((u⁻¹ : (ZMod (3 ^ 4))ˣ) : ZMod (3 ^ 4))) * 27 = 0 := by
      calc ((u : ZMod (3 ^ 4)) * ((u⁻¹ : (ZMod (3 ^ 4))ˣ) : ZMod (3 ^ 4))) * 27
          = ((u : ZMod (3 ^ 4)) * 27) * ((u⁻¹ : (ZMod (3 ^ 4))ˣ) : ZMod (3 ^ 4)) := by ring
        _ = 0 := by rw [h27, zero_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h27'
    exact (by decide : (27 : ZMod (3 ^ 4)) ≠ 0) h27'

/-- **Erratum 3 (Remark `r:Super` vs Definition `d:Proper` clarification)**:
at `p = 3, n = 3`, `h₁ = mkVec 3 0 0` and `h₂ = mkVec 3 0 9` in `ModHeisenberg 27` form a
special generating set `S = {h₁, h₂}` with `h₁, h₂` commuting and `ν(S†) = ν(h₁) = 1`, yet `h₂`
is NOT supercommuting with `h₁`. Replacing `h₂` with `h₁⁻¹ * h₂ = mkVec 0 0 9 = (mkVec 0 0 1) ^ 9`
(Lemma `super` (2)) produces a supercommuting, properly commuting special generating set for the
same subgroup. -/
theorem non_supercommuting_special_example :
    let h₁ : ModHeisenberg (3 ^ 3) := mkVec 3 0 0
    let h₂ : ModHeisenberg (3 ^ 3) := mkVec 3 0 9
    let h₂' : ModHeisenberg (3 ^ 3) := h₁⁻¹ * h₂
    h₁ ∉ center (ModHeisenberg (3 ^ 3)) ∧
      h₂ ∉ center (ModHeisenberg (3 ^ 3)) ∧
      Commute h₁ h₂ ∧
      errataNu h₁ = 1 ∧
      errataNu h₂ = 1 ∧
      (∀ w : ℕ, h₂ * (h₁ ^ w)⁻¹ ∉ center (ModHeisenberg (3 ^ 3))) ∧
      (∀ r₁' r₃' : ℕ,
        h₂ * ((mkVec (r₁' : ZMod (3 ^ 3)) 0 (r₃' : ZMod (3 ^ 3))) ^
          (3 ^ (3 - errataNu h₁)))⁻¹ ∉ center (ModHeisenberg (3 ^ 3))) ∧
      Subgroup.closure {h₁, h₂} = Subgroup.closure {h₁, h₂'} ∧
      h₂' = (mkVec 0 0 1) ^ (3 ^ (3 - errataNu h₁)) ∧
      zmodPartK (paperComm (mkVec (0 : ZMod (3 ^ 3)) 0 1) (mkVec 1 0 0)).z < errataNu h₁ := by
  intro h₁ h₂ h₂'
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h3k : zmodPartK (3 : ZMod (3 ^ 3)) = 1 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 1) (by omega) (by decide) (by decide)
  have h9k : zmodPartK (9 : ZMod (3 ^ 3)) = 2 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 2) (by omega) (by decide) (by decide)
  have h0k : zmodPartK (0 : ZMod (3 ^ 3)) = 3 := (zmodPartK_eq_n_iff hp3).mpr rfl
  have hnu1 : errataNu h₁ = 1 := by simp [errataNu, h₁, h3k, h0k]
  have hnu2 : errataNu h₂ = 1 := by simp [errataNu, h₂, h3k, h9k]
  have hprop_z : (paperComm (mkVec (0 : ZMod (3 ^ 3)) 0 1) (mkVec 1 0 0)).z =
      ((26 : ℕ) : ZMod (3 ^ 3)) * (3 : ZMod (3 ^ 3)) ^ 0 := by
    rw [paperComm_eq_mkVec]
    decide
  have hprop_k : zmodPartK (paperComm (mkVec (0 : ZMod (3 ^ 3)) 0 1) (mkVec 1 0 0)).z = 0 :=
    zmodPartK_unique hp3 (by rw [hprop_z]; decide) (r₀ := 26) (k₀ := 0)
      (by omega) (by decide) hprop_z
  refine ⟨?_, ?_, ?_, hnu1, hnu2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_center_iff]; decide
  · rw [mem_center_iff]; decide
  · change h₁ * h₂ = h₂ * h₁
    ext <;> decide
  · intro w hmem
    rw [mem_center_iff] at hmem
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
      HeisenbergGroup.inv_y, pow_eq_mkVec] at hmem
    have hy : (9 : ZMod (3 ^ 3)) = 0 := by simpa [h₁, h₂] using hmem.2
    exact (by decide : (9 : ZMod (3 ^ 3)) ≠ 0) hy
  · intro r₁' r₃' hmem
    rw [hnu1, mem_center_iff] at hmem
    simp only [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x, pow_eq_mkVec, Nat.cast_pow] at hmem
    have hx : (3 : ZMod 27) = (3 ^ 2 : ZMod 27) * (r₁' : ZMod 27) :=
      eq_of_sub_eq_zero (by simpa [h₂, sub_eq_add_neg] using hmem.1)
    have hmul3 : (3 : ZMod 27) * 3 = ((3 ^ 2 : ZMod 27) * (r₁' : ZMod 27)) * 3 :=
      congrArg (· * (3 : ZMod 27)) hx
    have h27 : (3 ^ 2 : ZMod 27) * (r₁' : ZMod 27) * 3 = 0 := by
      calc (3 ^ 2 : ZMod 27) * (r₁' : ZMod 27) * 3
          = (27 : ZMod 27) * (r₁' : ZMod 27) := by ring
        _ = 0 := by
            have : (27 : ZMod 27) = 0 := by decide
            rw [this, zero_mul]
    rw [h27] at hmul3
    exact (by decide : (3 : ZMod 27) * 3 ≠ 0) hmul3
  · refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert h₁ _)
      · rw [show h₂ = h₁ * h₂' by simp [h₂']]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert h₁ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert h₁ _)
      · exact Subgroup.mul_mem _ (Subgroup.inv_mem _
          (Subgroup.subset_closure (Set.mem_insert h₁ _)))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · rw [hnu1, pow_eq_mkVec]
    ext <;> decide
  · rw [hprop_k, hnu1]
    omega

end Erratum3

section NonVacuitySanityChecks

/-- **Non-vacuity sanity check (`p = 2, n = 2`, non-degenerate)**: the repaired short exact
sequence `heisenbergExtension` is inhabited on `ModHeisenberg 4 →* ModHeisenberg 2`,
`ModHeisenberg 4` has order `64`, kernel order `8`, nilpotency class `2`, and for the
non-degenerate element `h = mkVec 1 0 0` we have `|C(h)| = 16`, `|P(h)| = 32 = 2 * |C(h)|`, and
`|C(q(h))| = 4` (`|C(h)| = 2^2 * |C(q(h))|`). -/
theorem sanity_check_prime_two_n_two :
    let h : ModHeisenberg (2 ^ 2) := mkVec 1 0 0
    Nonempty (GroupExtension (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2))
        (ModHeisenberg (2 ^ 2)) (ModHeisenberg (2 ^ 1))) ∧
      Nat.card (ModHeisenberg (2 ^ 2)) = 64 ∧
      Nat.card ↥(heisenbergProj 2 2).ker = 8 ∧
      Group.nilpotencyClass (ModHeisenberg (2 ^ 2)) = 2 ∧
      h ∉ center (ModHeisenberg (2 ^ 2)) ∧
      errataNu h = 0 ∧
      Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (2 ^ 2)))) = 16 ∧
      Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 2 2)
        ({h} : Set (ModHeisenberg (2 ^ 2)))) = 32 ∧
      Nat.card ↥(centralizer ({heisenbergProj 2 2 h} : Set (ModHeisenberg (2 ^ 1)))) = 4 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have h1k : zmodPartK (1 : ZMod (2 ^ 2)) = 0 :=
    zmodPartK_unique hp2 (by decide) (r₀ := 1) (k₀ := 0) (by omega) (by decide) (by decide)
  have h0k : zmodPartK (0 : ZMod (2 ^ 2)) = 2 := (zmodPartK_eq_n_iff hp2).mpr rfl
  have hnc : (mkVec 1 0 0 : ModHeisenberg (2 ^ 2)) ∉ center (ModHeisenberg (2 ^ 2)) := by
    rw [mem_center_iff]; decide
  have hqx : (heisenbergProj 2 2 (mkVec 1 0 0)).x = 1 := by
    rw [heisenbergProj_apply]
    change ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.sub_le 2 1)) (ZMod (2 ^ (2 - 1))) 1 = 1
    exact map_one _
  have hqy : (heisenbergProj 2 2 (mkVec 1 0 0)).y = 0 := by
    rw [heisenbergProj_apply]
    change ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.sub_le 2 1)) (ZMod (2 ^ (2 - 1))) 0 = 0
    exact map_zero _
  have hCq : Nat.card ↥(centralizer ({heisenbergProj 2 2 (mkVec 1 0 0)} :
      Set (ModHeisenberg (2 ^ 1)))) = 4 := by
    let Cq := centralizer ({heisenbergProj 2 2 (mkVec 1 0 0)} : Set (ModHeisenberg (2 ^ 1)))
    have hbij : ↥Cq ≃ ZMod 2 × ZMod 2 :=
      { toFun := fun ⟨g, _⟩ ↦ (g.x, g.z)
        invFun := fun xz ↦ ⟨mkVec xz.1 xz.2 0, by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change (heisenbergProj 2 2 (mkVec 1 0 0)).x * 0 -
            (heisenbergProj 2 2 (mkVec 1 0 0)).y * xz.1 = 0
          rw [hqx, hqy, mul_zero, zero_mul, sub_zero]⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hg
          have hg' : (heisenbergProj 2 2 (mkVec 1 0 0)).x * g.y -
              (heisenbergProj 2 2 (mkVec 1 0 0)).y * g.x = 0 := hg
          rw [hqx, hqy, one_mul, zero_mul, sub_zero] at hg'
          exact Subtype.ext (HeisenbergGroup.ext rfl hg'.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, Nat.card_prod, Nat.card_zmod]
  have hC : Nat.card ↥(centralizer ({(mkVec 1 0 0 : ModHeisenberg (2 ^ 2))} :
      Set (ModHeisenberg (2 ^ 2)))) = 16 := by
    rw [card_centralizer_singleton_eq_sq_mul hp2 (by omega) hnc, hCq]
    norm_num
  have hP : Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 2 2)
      ({(mkVec 1 0 0 : ModHeisenberg (2 ^ 2))} : Set (ModHeisenberg (2 ^ 2)))) = 32 := by
    rw [card_pseudocentralizer_singleton_of_not_mem_center hp2 (by omega) hnc, hC]
  refine ⟨⟨heisenbergExtension (p := 2) (n := 2) (by decide) le_rfl⟩,
    by rw [card_modHeisenberg]; norm_num, card_ker_heisenbergProj hp2 (by omega),
    nilpotencyClass_eq_two (by norm_num), hnc, by simp [errataNu, h1k, h0k], hC, hP, hCq⟩

/-- **Non-vacuity sanity check (`p = 2, n = 2`, degenerate)**: for the degenerate non-central
element `h = mkVec 2 0 0 : ModHeisenberg 4`, `errataNu h = 1`, `q(h) = 1`, `|C(q(h))| = 8`,
`|C(h)| = 32 = 2^2 * |C(q(h))|`, and `|P(h)| = 64 = 2 * |C(h)|`. -/
theorem sanity_check_prime_two_degenerate :
    let h : ModHeisenberg (2 ^ 2) := mkVec 2 0 0
    h ∉ center (ModHeisenberg (2 ^ 2)) ∧
      errataNu h = 1 ∧
      heisenbergProj 2 2 h = 1 ∧
      Nat.card ↥(centralizer ({heisenbergProj 2 2 h} : Set (ModHeisenberg (2 ^ 1)))) = 8 ∧
      Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (2 ^ 2)))) = 32 ∧
      Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 2 2)
        ({h} : Set (ModHeisenberg (2 ^ 2)))) = 64 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have h2k : zmodPartK (2 : ZMod (2 ^ 2)) = 1 :=
    zmodPartK_unique hp2 (by decide) (r₀ := 1) (k₀ := 1) (by omega) (by decide) (by decide)
  have h0k : zmodPartK (0 : ZMod (2 ^ 2)) = 2 := (zmodPartK_eq_n_iff hp2).mpr rfl
  have hnc : (mkVec 2 0 0 : ModHeisenberg (2 ^ 2)) ∉ center (ModHeisenberg (2 ^ 2)) := by
    rw [mem_center_iff]; decide
  have hq : heisenbergProj 2 2 (mkVec 2 0 0) = 1 := by
    rw [heisenbergProj_apply]
    have hcast2 : ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.sub_le 2 1))
        (ZMod (2 ^ (2 - 1))) (2 : ℕ) = 0 := by
      rw [map_natCast]
      decide
    ext
    · exact hcast2
    · exact map_zero _
    · exact map_zero _
  have hCq : Nat.card ↥(centralizer ({heisenbergProj 2 2 (mkVec 2 0 0)} :
      Set (ModHeisenberg (2 ^ 1)))) = 8 := by
    rw [hq, Subgroup.centralizer_eq_top_iff_subset.mpr (by simp), Subgroup.card_top,
      card_modHeisenberg]
    norm_num
  have hC : Nat.card ↥(centralizer ({(mkVec 2 0 0 : ModHeisenberg (2 ^ 2))} :
      Set (ModHeisenberg (2 ^ 2)))) = 32 := by
    rw [card_centralizer_singleton_eq_sq_mul hp2 (by omega) hnc, hCq]
    norm_num
  have hP : Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 2 2)
      ({(mkVec 2 0 0 : ModHeisenberg (2 ^ 2))} : Set (ModHeisenberg (2 ^ 2)))) = 64 := by
    rw [card_pseudocentralizer_singleton_of_not_mem_center hp2 (by omega) hnc, hC]
  refine ⟨hnc, by simp [errataNu, h2k, h0k], hq, hCq, hC, hP⟩

/-- **Non-vacuity sanity check (`p = 3, n = 2`)**: `ModHeisenberg 9` has order `729`, kernel
order `27`, nilpotency class `2`, and for the non-degenerate element `h = mkVec 1 0 2` (with both
`x` and `y` units in `ZMod 9`), `|C(q(h))| = 9`, `|C(h)| = 81 = 3^2 * |C(q(h))|`, and
`|P(h)| = 243 = 3 * |C(h)|`. -/
theorem sanity_check_prime_three_n_two :
    let h : ModHeisenberg (3 ^ 2) := mkVec 1 0 2
    Nonempty (GroupExtension (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))
        (ModHeisenberg (3 ^ 2)) (ModHeisenberg (3 ^ 1))) ∧
      Nat.card (ModHeisenberg (3 ^ 2)) = 729 ∧
      Nat.card ↥(heisenbergProj 3 2).ker = 27 ∧
      Group.nilpotencyClass (ModHeisenberg (3 ^ 2)) = 2 ∧
      h ∉ center (ModHeisenberg (3 ^ 2)) ∧
      errataNu h = 0 ∧
      Nat.card ↥(centralizer ({h} : Set (ModHeisenberg (3 ^ 2)))) = 81 ∧
      Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 3 2)
        ({h} : Set (ModHeisenberg (3 ^ 2)))) = 243 ∧
      Nat.card ↥(centralizer ({heisenbergProj 3 2 h} : Set (ModHeisenberg (3 ^ 1)))) = 9 := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h1k : zmodPartK (1 : ZMod (3 ^ 2)) = 0 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 1) (k₀ := 0) (by omega) (by decide) (by decide)
  have h2k : zmodPartK (2 : ZMod (3 ^ 2)) = 0 :=
    zmodPartK_unique hp3 (by decide) (r₀ := 2) (k₀ := 0) (by omega) (by decide) (by decide)
  have hnc : (mkVec 1 0 2 : ModHeisenberg (3 ^ 2)) ∉ center (ModHeisenberg (3 ^ 2)) := by
    rw [mem_center_iff]; decide
  have hqx : (heisenbergProj 3 2 (mkVec 1 0 2)).x = 1 := by
    rw [heisenbergProj_apply]
    change ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le 2 1)) (ZMod (3 ^ (2 - 1))) 1 = 1
    exact map_one _
  have hqy : (heisenbergProj 3 2 (mkVec 1 0 2)).y = 2 := by
    rw [heisenbergProj_apply]
    change ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le 2 1)) (ZMod (3 ^ (2 - 1))) (2 : ℕ) = 2
    rw [map_natCast]
    rfl
  have hCq : Nat.card ↥(centralizer ({heisenbergProj 3 2 (mkVec 1 0 2)} :
      Set (ModHeisenberg (3 ^ 1)))) = 9 := by
    let Cq := centralizer ({heisenbergProj 3 2 (mkVec 1 0 2)} : Set (ModHeisenberg (3 ^ 1)))
    have hbij : ↥Cq ≃ ZMod 3 × ZMod 3 :=
      { toFun := fun ⟨g, _⟩ ↦ (g.x, g.z)
        invFun := fun xz ↦ ⟨mkVec xz.1 xz.2 (2 * xz.1), by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
          change (heisenbergProj 3 2 (mkVec 1 0 2)).x * (2 * xz.1) -
            (heisenbergProj 3 2 (mkVec 1 0 2)).y * xz.1 = 0
          rw [hqx, hqy]
          ring⟩
        left_inv := fun ⟨g, hg⟩ ↦ by
          rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hg
          have hg' : (heisenbergProj 3 2 (mkVec 1 0 2)).x * g.y -
              (heisenbergProj 3 2 (mkVec 1 0 2)).y * g.x = 0 := hg
          rw [hqx, hqy, one_mul] at hg'
          have hy_eq : g.y = 2 * g.x := by linear_combination hg'
          exact Subtype.ext (HeisenbergGroup.ext rfl hy_eq.symm rfl)
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, Nat.card_prod, Nat.card_zmod]
  have hC : Nat.card ↥(centralizer ({(mkVec 1 0 2 : ModHeisenberg (3 ^ 2))} :
      Set (ModHeisenberg (3 ^ 2)))) = 81 := by
    rw [card_centralizer_singleton_eq_sq_mul hp3 (by omega) hnc, hCq]
    norm_num
  have hP : Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj 3 2)
      ({(mkVec 1 0 2 : ModHeisenberg (3 ^ 2))} : Set (ModHeisenberg (3 ^ 2)))) = 243 := by
    rw [card_pseudocentralizer_singleton_of_not_mem_center hp3 (by omega) hnc, hC]
  refine ⟨⟨heisenbergExtension (p := 3) (n := 2) (by decide) le_rfl⟩,
    by rw [card_modHeisenberg]; norm_num, card_ker_heisenbergProj hp3 (by omega),
    nilpotencyClass_eq_two (by norm_num), hnc, by simp [errataNu, h1k, h2k], hC, hP, hCq⟩

/-- **Non-vacuity sanity check (`⊤` subgroup for any prime `p` and `n ≥ 1`)**:
`|C(⊤)| = p ^ n` and `|P(⊤)| = p ^ (n + 2) = p ^ 2 * |C(⊤)|`. -/
theorem sanity_check_top_subgroup {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.card ↥(centralizer ((⊤ : Subgroup (ModHeisenberg (p ^ n))) :
        Set (ModHeisenberg (p ^ n)))) = p ^ n ∧
      Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
        ((⊤ : Subgroup (ModHeisenberg (p ^ n))) : Set (ModHeisenberg (p ^ n)))) =
        p ^ (n + 2) := by
  have card_center_mod : ∀ m : ℕ,
      Nat.card ↥(centralizer ((⊤ : Subgroup (ModHeisenberg (p ^ m))) :
        Set (ModHeisenberg (p ^ m)))) = p ^ m := by
    intro m
    have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
    have hceq : centralizer ((⊤ : Subgroup (ModHeisenberg (p ^ m))) :
        Set (ModHeisenberg (p ^ m))) = center (ModHeisenberg (p ^ m)) := by
      ext g
      simp [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff, eq_comm]
    rw [hceq]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [pow_zero]
      have : Subsingleton (ModHeisenberg 1) := ⟨fun a b ↦
        HeisenbergGroup.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          (Subsingleton.elim _ _)⟩
      exact Nat.card_unique
    · have hbij : ↥(center (ModHeisenberg (p ^ m))) ≃ ZMod (p ^ m) :=
        { toFun := fun g ↦ g.1.z
          invFun := fun z ↦ ⟨mkVec 0 z 0, mem_center_iff.mpr ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨g, hg⟩ ↦ by
            obtain ⟨hx, hy⟩ := mem_center_iff.mp hg
            exact Subtype.ext (HeisenbergGroup.ext hx.symm hy.symm rfl)
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr hbij, Nat.card_zmod]
  refine ⟨card_center_mod n, ?_⟩
  rw [card_pseudocentralizer_heisenbergProj hp hn ⊤,
    Subgroup.map_top_of_surjective _ (heisenbergProj_surjective p n), card_center_mod (n - 1),
    ← pow_add, show 3 + (n - 1) = n + 2 by omega]

end NonVacuitySanityChecks

end Papers.arxiv_2405_07080
