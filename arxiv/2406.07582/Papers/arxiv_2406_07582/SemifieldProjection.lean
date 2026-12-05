module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakanishi,
"Addendum to 'Structure of seeds in generalized cluster algebras'",
arXiv:2406.07582 (v1), https://arxiv.org/abs/2406.07582v1.
Original paper copyright (c) 2024 Tomoki Nakanishi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Algebra.ClusterAlgebra.Generalized
public import PaperLib.Algebra.ClusterAlgebra.YSeed

/-!
# Semifield Completion $\mathbb{P} \sqcup \{0\}$ and Cone Projection

Formalizes the semifield extension setup of Tomoki Nakanishi, *Addendum to "Structure of seeds in
generalized cluster algebras"* (`arXiv:2406.07582v1`, `24n2.tex`, lines 31–41 and 80):

1. **Absorbing-zero completion `SemifieldAdjoinZero ℙ` ($\mathbb{P} \sqcup \{0\}$)**:
   Adjoins an absorbing zero element $0 \notin \mathbb{P}$ to a coefficient semifield $\mathbb{P}$,
   equipping $\mathbb{P} \sqcup \{0\}$ with a canonical `CommSemiring` structure, `NoZeroDivisors`,
   and functorial maps `SemifieldAdjoinZero.mapHom` along `CoefficientSemifieldHom`.
2. **Canonical cone projection `semifieldTilde` ($z \mapsto \tilde z$)**:
   Constructs the injective semiring embedding `coneToGroupRing : MonoidAlgebra ℕ ℙ →+*
   MonoidAlgebra ℤ ℙ` ($\mathbb{Z}_{\ge 0}\mathbb{P} \hookrightarrow \mathbb{Z}\mathbb{P}$) and
   `semifieldTilde : MonoidAlgebra ℕ ℙ →+* SemifieldAdjoinZero ℙ` sending $0 \mapsto 0$
   and $\sum_j m_j p_j \mapsto \bigoplus_j m_j p_j \in \mathbb{P}$.
3. **Extended exchange data `AddendumExchangeData` and denominator `addendumYDenom`**:
   Packages positive degrees $d_k > 0$ and reciprocal extended coefficients $z_{k, s} \in
   \mathbb{Z}_{\ge 0}\mathbb{P}$, proves reciprocity of $\tilde z_{k, s}$, and establishes that
   zero summands $\tilde z_{k, s} = 0$ drop out of $\bigoplus_{s=0}^{d_k} \tilde z_{k, s}
   y_k^{\varepsilon s}$.

## Main declarations

- `Papers.arxiv_2406_07582.SemifieldAdjoinZero`,
  `Papers.arxiv_2406_07582.SemifieldAdjoinZero.IsPos`,
  `Papers.arxiv_2406_07582.SemifieldAdjoinZero.toSemifield`,
  `Papers.arxiv_2406_07582.SemifieldAdjoinZero.mapHom`,
  `Papers.arxiv_2406_07582.SemifieldAdjoinZero.sum_ne_zero_of_exists_ne_zero`,
  `Papers.arxiv_2406_07582.SemifieldAdjoinZero.sum_filter_ne_zero`
- `Papers.arxiv_2406_07582.coneToGroupRing`,
  `Papers.arxiv_2406_07582.coneToGroupRing_injective`,
  `Papers.arxiv_2406_07582.semifieldNsmul`,
  `Papers.arxiv_2406_07582.semifieldTilde`,
  `Papers.arxiv_2406_07582.semifieldTilde_single_pos`,
  `Papers.arxiv_2406_07582.semifieldTilde_eq_zero_iff`,
  `Papers.arxiv_2406_07582.semifieldTilde_eq_sum_support`,
  `Papers.arxiv_2406_07582.mapHom_semifieldTilde`
- `Papers.arxiv_2406_07582.AddendumExchangeData`,
  `Papers.arxiv_2406_07582.AddendumExchangeData.tildeZ`,
  `Papers.arxiv_2406_07582.AddendumExchangeData.isReciprocalCoeffs_tildeZ`,
  `Papers.arxiv_2406_07582.AddendumExchangeData.map`,
  `Papers.arxiv_2406_07582.AddendumExchangeData.gyodaDegreeTwo`,
  `Papers.arxiv_2406_07582.addendumYDenom`,
  `Papers.arxiv_2406_07582.of_addendumYDenom_eq_sum_filter_tildeZ_ne_zero`,
  `Papers.arxiv_2406_07582.addendumYDenom_neg_one`

## Source correspondence

- `24n2.tex`, lines 31–41 and 80: `SemifieldAdjoinZero`, `coneToGroupRing`, `semifieldNsmul`,
  `semifieldTilde`, `AddendumExchangeData`, `addendumYDenom`,
  `of_addendumYDenom_eq_sum_filter_tildeZ_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07582

open TauCeti

/-! ### 1. Semiring Completion `SemifieldAdjoinZero ℙ` ($\mathbb{P} \sqcup \{0\}$) -/

/-- Coefficient semifield `ℙ` adjoined with absorbing zero ($\mathbb{P} \sqcup \{0\}$). -/
inductive SemifieldAdjoinZero (ℙ : Type*) : Type _
  /-- The adjoined zero element $0 \notin \mathbb{P}$. -/
  | zero : SemifieldAdjoinZero ℙ
  /-- Canonical inclusion of $p \in \mathbb{P}$ into $\mathbb{P} \sqcup \{0\}$. -/
  | of (p : ℙ) : SemifieldAdjoinZero ℙ
  deriving DecidableEq

namespace SemifieldAdjoinZero

section Basic
variable {ℙ : Type*}

/-- Zero instance identifying `SemifieldAdjoinZero.zero` with `0`. -/
instance instZero : Zero (SemifieldAdjoinZero ℙ) := ⟨.zero⟩
/-- Definitional equality `.zero = 0` in `SemifieldAdjoinZero ℙ`. -/
@[grind =] theorem zero_def : (.zero : SemifieldAdjoinZero ℙ) = 0 := rfl
/-- Every embedded semifield element `.of p` is nonzero. -/
@[simp] theorem of_ne_zero (p : ℙ) : (.of p : SemifieldAdjoinZero ℙ) ≠ 0 := nofun
/-- The inclusion `SemifieldAdjoinZero.of : ℙ → SemifieldAdjoinZero ℙ` is injective. -/
theorem of_injective : Function.Injective (of : ℙ → SemifieldAdjoinZero ℙ) := fun _ _ h ↦ of.inj h
/-- Injectivity rewrite `.of p = .of q ↔ p = q`. -/
@[grind =] theorem of_inj {p q : ℙ} : (.of p : SemifieldAdjoinZero ℙ) = .of q ↔ p = q :=
  of_injective.eq_iff

/-- Predicate characterizing elements of `SemifieldAdjoinZero ℙ` lying in `ℙ`. -/
def IsPos : SemifieldAdjoinZero ℙ → Prop
  | .zero => False
  | .of _ => True
/-- Definitional unfolding of `SemifieldAdjoinZero.IsPos`. -/
theorem isPos_def (x : SemifieldAdjoinZero ℙ) :
    x.IsPos ↔ match x with | .zero => False | .of _ => True := Iff.rfl
/-- `x.IsPos` holds if and only if `x ≠ 0`. -/
@[simp, grind =] theorem isPos_iff_ne_zero {x : SemifieldAdjoinZero ℙ} : x.IsPos ↔ x ≠ 0 := by
  cases x <;> simp [IsPos, zero_def]
/-- An element of `SemifieldAdjoinZero ℙ` is nonzero iff it is of the form `.of p`. -/
theorem ne_zero_iff_exists {x : SemifieldAdjoinZero ℙ} : x ≠ 0 ↔ ∃ p : ℙ, x = .of p := by
  cases x with
  | zero => simp [zero_def]
  | of p => exact ⟨fun _ ↦ ⟨p, rfl⟩, fun _ ↦ of_ne_zero p⟩

/-- Extract the underlying semifield element from a nonzero `x : SemifieldAdjoinZero ℙ`. -/
def toSemifield : (x : SemifieldAdjoinZero ℙ) → x ≠ 0 → ℙ
  | .zero, hx => False.elim (hx rfl)
  | .of p, _ => p
/-- Definitional unfolding of `SemifieldAdjoinZero.toSemifield`. -/
theorem toSemifield_def (x : SemifieldAdjoinZero ℙ) (hx : x ≠ 0) :
    x.toSemifield hx = match x, hx with | .zero, hx => False.elim (hx rfl) | .of p, _ => p := rfl
/-- Re-embedding `x.toSemifield hx` recovers `x`. -/
@[simp, grind =] theorem of_toSemifield (x : SemifieldAdjoinZero ℙ) (hx : x ≠ 0) :
    of (x.toSemifield hx) = x := by
  cases x with
  | zero => exact False.elim (hx rfl)
  | of _ => rfl
/-- Extracting from `of p` returns `p`. -/
@[simp, grind =] theorem toSemifield_of (p : ℙ) (hx : (of p : SemifieldAdjoinZero ℙ) ≠ 0) :
    (of p).toSemifield hx = p := rfl
end Basic

section Semiring
variable {ℙ ℚ' : Type*} [CoefficientSemifield ℙ] [CoefficientSemifield ℚ']

/-- Addition on `SemifieldAdjoinZero ℙ` extending `+` on `ℙ` with identity `0`. -/
def add : SemifieldAdjoinZero ℙ → SemifieldAdjoinZero ℙ → SemifieldAdjoinZero ℙ
  | .zero, y => y
  | x, .zero => x
  | .of a, .of b => .of (a + b)

/-- Multiplication on `SemifieldAdjoinZero ℙ` extending `*` on `ℙ` with absorbing `0`. -/
def mul : SemifieldAdjoinZero ℙ → SemifieldAdjoinZero ℙ → SemifieldAdjoinZero ℙ
  | .zero, _ => .zero
  | _, .zero => .zero
  | .of a, .of b => .of (a * b)

/-- Multiplicative identity `1 = .of 1` in `SemifieldAdjoinZero ℙ`. -/
instance instOne : One (SemifieldAdjoinZero ℙ) := ⟨.of 1⟩
/-- Addition instance on `SemifieldAdjoinZero ℙ`. -/
instance instAdd : Add (SemifieldAdjoinZero ℙ) := ⟨add⟩
/-- Multiplication instance on `SemifieldAdjoinZero ℙ`. -/
instance instMul : Mul (SemifieldAdjoinZero ℙ) := ⟨mul⟩

/-- Multiplicative unit compatibility `of 1 = 1`. -/
@[simp, grind =] theorem of_one : (of (1 : ℙ) : SemifieldAdjoinZero ℙ) = 1 := rfl
/-- Additive compatibility `of a + of b = of (a + b)`. -/
@[simp, grind =] theorem of_add (a b : ℙ) : (of a : SemifieldAdjoinZero ℙ) + of b = of (a + b) :=
  rfl
/-- Multiplicative compatibility `of a * of b = of (a * b)`. -/
@[simp, grind =] theorem of_mul (a b : ℙ) : (of a : SemifieldAdjoinZero ℙ) * of b = of (a * b) :=
  rfl

/-- Commutative semiring structure on `SemifieldAdjoinZero ℙ`. -/
instance instCommSemiring : CommSemiring (SemifieldAdjoinZero ℙ) where
  add := (· + ·)
  add_assoc a b c := by
    change add (add a b) c = add a (add b c)
    cases a <;> cases b <;> cases c <;> simp [add, add_assoc]
  zero := 0
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by change add a b = add b a; cases a <;> cases b <;> simp [add, add_comm]
  mul := (· * ·)
  left_distrib a b c := by
    change mul a (add b c) = add (mul a b) (mul a c)
    cases a <;> cases b <;> cases c <;> simp [add, mul, mul_add]
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    cases a <;> cases b <;> cases c <;> simp [add, mul, add_mul]
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_assoc a b c := by
    change mul (mul a b) c = mul a (mul b c)
    cases a <;> cases b <;> cases c <;> simp [mul, mul_assoc]
  one := 1
  one_mul a := by change mul (.of 1) a = a; cases a <;> simp [mul]
  mul_one a := by change mul a (.of 1) = a; cases a <;> simp [mul]
  npow := npowRec
  mul_comm a b := by change mul a b = mul b a; cases a <;> cases b <;> simp [mul, mul_comm]

/-- `SemifieldAdjoinZero ℙ` is nontrivial (`1 = .of 1 ≠ 0`). -/
instance instNontrivial : Nontrivial (SemifieldAdjoinZero ℙ) := ⟨⟨of 1, 0, of_ne_zero 1⟩⟩

/-- `SemifieldAdjoinZero ℙ` has no zero divisors because `ℙ` is closed under multiplication. -/
instance instNoZeroDivisors : NoZeroDivisors (SemifieldAdjoinZero ℙ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    cases a with
    | zero => exact Or.inl rfl
    | of _ => cases b with | zero => exact Or.inr rfl | of _ => exact absurd hab (of_ne_zero _)

/-- Natural power compatibility `(of a) ^ n = of (a ^ n)`. -/
@[simp, grind =] theorem of_pow (a : ℙ) (n : ℕ) :
    (of a : SemifieldAdjoinZero ℙ) ^ n = of (a ^ n) := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ, pow_succ, ih, of_mul]

/-- A sum of two elements in `SemifieldAdjoinZero ℙ` vanishes iff both vanish. -/
@[simp, grind =] theorem add_eq_zero_iff {x y : SemifieldAdjoinZero ℙ} :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by cases x <;> cases y <;> simp [zero_def]

/-- Positive natural scalar multiples of `of p` in `SemifieldAdjoinZero ℙ` are nonzero. -/
theorem nsmul_of_ne_zero {m : ℕ} (hm : 0 < m) (p : ℙ) :
    m • (of p : SemifieldAdjoinZero ℙ) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [succ_nsmul]; exact fun h ↦ of_ne_zero p (add_eq_zero_iff.mp h).2

/-- A finite sum in `SemifieldAdjoinZero ℙ` vanishes iff every summand vanishes. -/
@[simp, grind =] theorem sum_eq_zero_iff {ι : Type*} {S : Finset ι}
    {f : ι → SemifieldAdjoinZero ℙ} : ∑ s ∈ S, f s = 0 ↔ ∀ s ∈ S, f s = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

/-- If a finite sum in `SemifieldAdjoinZero ℙ` has a nonzero summand, the entire sum is nonzero. -/
theorem sum_ne_zero_of_exists_ne_zero {ι : Type*} {S : Finset ι} {f : ι → SemifieldAdjoinZero ℙ}
    (h : ∃ s ∈ S, f s ≠ 0) : ∑ s ∈ S, f s ≠ 0 := by
  obtain ⟨s, hs, hfs⟩ := h; exact fun hsum ↦ hfs (sum_eq_zero_iff.mp hsum s hs)

/-- Restricting a finite sum in `SemifieldAdjoinZero ℙ` to nonzero summands leaves it unchanged. -/
theorem sum_filter_ne_zero {ι : Type*} (S : Finset ι) (f : ι → SemifieldAdjoinZero ℙ)
    [DecidablePred fun s ↦ f s ≠ 0] : (∑ s ∈ S with f s ≠ 0, f s) = ∑ s ∈ S, f s :=
  Finset.sum_filter_ne_zero S

/-- Ring homomorphism induced functorially by a `CoefficientSemifieldHom ℙ ℚ'`. -/
def mapHom (φ : CoefficientSemifieldHom ℙ ℚ') :
    SemifieldAdjoinZero ℙ →+* SemifieldAdjoinZero ℚ' where
  toFun
    | .zero => 0
    | .of p => .of (φ p)
  map_zero' := rfl
  map_one' := by simp
  map_add' a b := by cases a <;> cases b <;> simp [zero_def, map_add]
  map_mul' a b := by cases a <;> cases b <;> simp [zero_def, map_mul]

/-- Definitional unfolding of `SemifieldAdjoinZero.mapHom`. -/
theorem mapHom_def (φ : CoefficientSemifieldHom ℙ ℚ') (x : SemifieldAdjoinZero ℙ) :
    mapHom φ x = match x with | .zero => 0 | .of p => .of (φ p) := rfl
/-- Evaluation of `mapHom φ` on `of p`. -/
@[simp, grind =] theorem mapHom_of (φ : CoefficientSemifieldHom ℙ ℚ') (p : ℙ) :
    mapHom φ (of p) = of (φ p) := rfl
/-- `mapHom φ x = 0` iff `x = 0`. -/
@[simp, grind =] theorem mapHom_eq_zero_iff (φ : CoefficientSemifieldHom ℙ ℚ')
    {x : SemifieldAdjoinZero ℙ} : mapHom φ x = 0 ↔ x = 0 := by cases x <;> simp [zero_def]
/-- Compatibility of `toSemifield` with `mapHom φ`. -/
@[simp, grind =] theorem toSemifield_mapHom (φ : CoefficientSemifieldHom ℙ ℚ')
    (x : SemifieldAdjoinZero ℙ) (hx : x ≠ 0) (hx' : mapHom φ x ≠ 0) :
    (mapHom φ x).toSemifield hx' = φ (x.toSemifield hx) := by
  cases x with
  | zero => exact False.elim (hx rfl)
  | of _ => rfl
end Semiring
end SemifieldAdjoinZero

/-! ### 2. Canonical Projection `semifieldTilde` (`24n2.tex` lines 33–41) -/

section SemifieldTilde
variable {ℙ ℚ' : Type*} [CoefficientSemifield ℙ] [CoefficientSemifield ℚ']

/-- Canonical semiring embedding `MonoidAlgebra ℕ ℙ →+* MonoidAlgebra ℤ ℙ`. -/
noncomputable def coneToGroupRing : MonoidAlgebra ℕ ℙ →+* MonoidAlgebra ℤ ℙ :=
  MonoidAlgebra.mapRingHom ℙ (Int.ofNatHom : ℕ →+* ℤ)
/-- Definitional unfolding of `coneToGroupRing`. -/
theorem coneToGroupRing_def : (coneToGroupRing : MonoidAlgebra ℕ ℙ →+* MonoidAlgebra ℤ ℙ) =
    MonoidAlgebra.mapRingHom ℙ (Int.ofNatHom : ℕ →+* ℤ) := rfl
/-- Coefficient extraction on `coneToGroupRing z`. -/
@[simp, grind =] theorem coeff_coneToGroupRing (z : MonoidAlgebra ℕ ℙ) (p : ℙ) :
    (coneToGroupRing z).coeff p = (z.coeff p : ℤ) := by simp [coneToGroupRing_def]
/-- Evaluation of `coneToGroupRing` on a single monomial `MonoidAlgebra.single p m`. -/
@[simp, grind =] theorem coneToGroupRing_single (p : ℙ) (m : ℕ) :
    coneToGroupRing (MonoidAlgebra.single p m) = MonoidAlgebra.single p (m : ℤ) := by
  simp [coneToGroupRing_def]
/-- The canonical cone-to-group-ring map `MonoidAlgebra ℕ ℙ →+* MonoidAlgebra ℤ ℙ` is injective. -/
theorem coneToGroupRing_injective :
    Function.Injective (coneToGroupRing : MonoidAlgebra ℕ ℙ →+* MonoidAlgebra ℤ ℙ) := by
  intro x y h; ext p
  have hp : (coneToGroupRing x).coeff p = (coneToGroupRing y).coeff p := by rw [h]
  exact Nat.cast_inj.mp (by simpa only [coeff_coneToGroupRing] using hp)

/-- Positive integer scalar multiple $m p = p \oplus \dots \oplus p$ ($m > 0$ summands) in `ℙ`. -/
def semifieldNsmul (m : ℕ) (hm : 0 < m) (p : ℙ) : ℙ :=
  (m • SemifieldAdjoinZero.of p).toSemifield (SemifieldAdjoinZero.nsmul_of_ne_zero hm p)
/-- Definitional unfolding of `semifieldNsmul`. -/
theorem semifieldNsmul_def (m : ℕ) (hm : 0 < m) (p : ℙ) : semifieldNsmul m hm p =
    (m • SemifieldAdjoinZero.of p).toSemifield (SemifieldAdjoinZero.nsmul_of_ne_zero hm p) := rfl
/-- Embedding `semifieldNsmul m hm p` into `SemifieldAdjoinZero ℙ` equals `m • .of p`. -/
@[simp, grind =] theorem of_semifieldNsmul {m : ℕ} (hm : 0 < m) (p : ℙ) :
    SemifieldAdjoinZero.of (semifieldNsmul m hm p) = m • SemifieldAdjoinZero.of p :=
  SemifieldAdjoinZero.of_toSemifield _ _
/-- Right-distributivity of `ℙ`-multiplication over `semifieldNsmul`. -/
@[simp, grind =] theorem semifieldNsmul_mul (m : ℕ) (hm : 0 < m) (p q : ℙ) :
    semifieldNsmul m hm (p * q) = semifieldNsmul m hm p * q := by
  apply SemifieldAdjoinZero.of_injective
  rw [of_semifieldNsmul, ← SemifieldAdjoinZero.of_mul, ← SemifieldAdjoinZero.of_mul,
    of_semifieldNsmul, smul_mul_assoc]
/-- Functoriality of `semifieldNsmul` under `CoefficientSemifieldHom`. -/
@[simp, grind =] theorem map_semifieldNsmul (φ : CoefficientSemifieldHom ℙ ℚ') (m : ℕ) (hm : 0 < m)
    (p : ℙ) : φ (semifieldNsmul m hm p) = semifieldNsmul m hm (φ p) := by
  apply SemifieldAdjoinZero.of_injective
  have h := congr_arg (SemifieldAdjoinZero.mapHom φ) (of_semifieldNsmul hm p)
  rwa [SemifieldAdjoinZero.mapHom_of, map_nsmul, SemifieldAdjoinZero.mapHom_of,
    ← of_semifieldNsmul hm] at h

/-- Canonical projection $z \mapsto \tilde z$ (`MonoidAlgebra ℕ ℙ →+* SemifieldAdjoinZero ℙ`). -/
noncomputable def semifieldTilde : MonoidAlgebra ℕ ℙ →+* SemifieldAdjoinZero ℙ :=
  (MonoidAlgebra.lift ℕ (SemifieldAdjoinZero ℙ) ℙ
    ⟨⟨SemifieldAdjoinZero.of, rfl⟩, SemifieldAdjoinZero.of_mul⟩).toRingHom
/-- Definitional unfolding of `semifieldTilde`. -/
theorem semifieldTilde_def : (semifieldTilde : MonoidAlgebra ℕ ℙ →+* SemifieldAdjoinZero ℙ) =
    (MonoidAlgebra.lift ℕ (SemifieldAdjoinZero ℙ) ℙ
      ⟨⟨SemifieldAdjoinZero.of, rfl⟩, SemifieldAdjoinZero.of_mul⟩).toRingHom := rfl
/-- For $z = 0 \in \mathbb{Z}_{\ge 0}\mathbb{P}$, $\tilde z = 0 \in \mathbb{P} \sqcup \{0\}$. -/
@[grind =] theorem semifieldTilde_zero : semifieldTilde (0 : MonoidAlgebra ℕ ℙ) = 0 :=
  map_zero semifieldTilde
/-- Evaluation of `semifieldTilde` on a single term `MonoidAlgebra.single p m`. -/
@[simp, grind =] theorem semifieldTilde_single (p : ℙ) (m : ℕ) :
    semifieldTilde (MonoidAlgebra.single p m) = m • SemifieldAdjoinZero.of p := by
  simp only [semifieldTilde_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MonoidAlgebra.lift_single]; rfl
/-- Positive monomial projection `semifieldTilde (single p m) = .of (semifieldNsmul m hm p)`. -/
theorem semifieldTilde_single_pos {p : ℙ} {m : ℕ} (hm : 0 < m) :
    semifieldTilde (MonoidAlgebra.single p m) = .of (semifieldNsmul m hm p) := by
  rw [semifieldTilde_single, of_semifieldNsmul]
/-- Explicit support expansion $\tilde z = \sum_{p \in \mathrm{supp}(z)} z_p \cdot p$. -/
theorem semifieldTilde_eq_sum_support (z : MonoidAlgebra ℕ ℙ) :
    semifieldTilde z = ∑ p ∈ z.coeff.support, z.coeff p • SemifieldAdjoinZero.of p := by
  conv_lhs => rw [← z.sum_coeff_single]
  rw [Finsupp.sum, map_sum]; exact Finset.sum_congr rfl fun p _ ↦ semifieldTilde_single p _
/-- Support expansion of `semifieldTilde z` paired with `∀ p ∈ z.coeff.support, 0 < z.coeff p`. -/
theorem semifieldTilde_support_spec (z : MonoidAlgebra ℕ ℙ) :
    semifieldTilde z = ∑ p ∈ z.coeff.support, z.coeff p • SemifieldAdjoinZero.of p ∧
      ∀ p ∈ z.coeff.support, 0 < z.coeff p :=
  ⟨semifieldTilde_eq_sum_support z, fun _ hp ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)⟩
/-- `semifieldTilde z = 0` iff `z = 0`; every nonzero $z$ lands inside `ℙ`. -/
@[simp, grind =] theorem semifieldTilde_eq_zero_iff {z : MonoidAlgebra ℕ ℙ} :
    semifieldTilde z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ map_zero semifieldTilde⟩
  rw [semifieldTilde_eq_sum_support, SemifieldAdjoinZero.sum_eq_zero_iff] at hz
  ext p; rw [MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]; by_contra hp0
  have hterm := hz p (Finsupp.mem_support_iff.mpr hp0)
  rw [← of_semifieldNsmul (Nat.pos_of_ne_zero hp0) p] at hterm
  exact SemifieldAdjoinZero.of_ne_zero _ hterm
/-- Naturality of `semifieldTilde` with respect to `CoefficientSemifieldHom`. -/
@[simp, grind =] theorem mapHom_semifieldTilde (φ : CoefficientSemifieldHom ℙ ℚ')
    (z : MonoidAlgebra ℕ ℙ) : SemifieldAdjoinZero.mapHom φ (semifieldTilde z) =
      semifieldTilde (MonoidAlgebra.mapDomain φ z) := by
  have hhom : (SemifieldAdjoinZero.mapHom φ).comp semifieldTilde =
      semifieldTilde.comp (MonoidAlgebra.mapDomainRingHom ℕ φ.toMonoidHom) := by
    apply MonoidAlgebra.ringHom_ext; · intro n; simp
    intro p; change SemifieldAdjoinZero.mapHom φ (semifieldTilde (MonoidAlgebra.single p 1)) =
      semifieldTilde (MonoidAlgebra.mapDomain φ (MonoidAlgebra.single p 1)); simp
  exact RingHom.congr_fun hhom z
end SemifieldTilde

/-! ### 3. Extended Exchange Data `AddendumExchangeData` and `addendumYDenom` -/

/-- Extended generalized cluster exchange data: positive degrees $d_k > 0$ and reciprocal tuples
$z_{k, s} \in \mathbb{Z}_{\ge 0}\mathbb{P}$. -/
@[ext]
structure AddendumExchangeData (K ℙ : Type*) [CoefficientSemifield ℙ] where
  /-- Positive exchange polynomial degree $d_k$ in each direction `k : K`. -/
  d : K → ℕ
  /-- Strict positivity $0 < d_k$. -/
  d_pos : ∀ k, 0 < d k
  /-- Extended exchange coefficients $z_{k, s} \in \mathbb{Z}_{\ge 0}\mathbb{P}$. -/
  z : (k : K) → Fin (d k + 1) → MonoidAlgebra ℕ ℙ
  /-- Reciprocity ($z_{k, 0} = z_{k, d_k} = 1$ and $z_{k, d_k - s} = z_{k, s}$). -/
  reciprocal : ∀ k, IsReciprocalCoeffs (z k)

namespace AddendumExchangeData

section TildeZ
variable {K ℙ : Type*} [CoefficientSemifield ℙ] (D : AddendumExchangeData K ℙ)

/-- Leading degree-`0` extended coefficient equals `1`. -/
@[simp, grind =] theorem z_zero (k : K) : D.z k 0 = 1 := (D.reciprocal k).1
/-- Trailing degree-`d k` extended coefficient equals `1`. -/
@[simp, grind =] theorem z_last (k : K) : D.z k ⟨D.d k, Nat.lt_succ_self (D.d k)⟩ = 1 :=
  (D.reciprocal k).2.1
/-- Reciprocity symmetry `D.z k s.rev = D.z k s`. -/
@[simp, grind =] theorem z_rev (k : K) (s : Fin (D.d k + 1)) : D.z k s.rev = D.z k s :=
  (D.reciprocal k).2.2 s

/-- Projected semifield exchange coefficients $\tilde z_{k, s} \in \mathbb{P} \sqcup \{0\}$. -/
noncomputable def tildeZ (k : K) (s : Fin (D.d k + 1)) : SemifieldAdjoinZero ℙ :=
  semifieldTilde (D.z k s)
/-- Definitional unfolding of `AddendumExchangeData.tildeZ`. -/
theorem tildeZ_def (k : K) (s : Fin (D.d k + 1)) : D.tildeZ k s = semifieldTilde (D.z k s) := rfl
/-- Leading degree-`0` projected coefficient equals `1`. -/
@[simp, grind =] theorem tildeZ_zero (k : K) : D.tildeZ k 0 = 1 := by simp [tildeZ_def]
/-- Trailing degree-`d k` projected coefficient equals `1`. -/
@[simp, grind =] theorem tildeZ_last (k : K) : D.tildeZ k ⟨D.d k, Nat.lt_succ_self (D.d k)⟩ = 1 :=
  by simp [tildeZ_def]
/-- Reciprocity symmetry `D.tildeZ k s.rev = D.tildeZ k s`. -/
@[simp, grind =] theorem tildeZ_rev (k : K) (s : Fin (D.d k + 1)) :
    D.tildeZ k s.rev = D.tildeZ k s := by simp [tildeZ_def]
/-- The projected semifield coefficients `D.tildeZ k` satisfy `IsReciprocalCoeffs`. -/
theorem isReciprocalCoeffs_tildeZ (k : K) : IsReciprocalCoeffs (D.tildeZ k) :=
  isReciprocalCoeffs_map semifieldTilde (D.reciprocal k)
/-- `D.tildeZ k s = 0` holds if and only if `D.z k s = 0`. -/
@[simp, grind =] theorem tildeZ_eq_zero_iff (k : K) (s : Fin (D.d k + 1)) :
    D.tildeZ k s = 0 ↔ D.z k s = 0 := semifieldTilde_eq_zero_iff
end TildeZ

section Map
variable {K ℙ ℚ' : Type*} [CoefficientSemifield ℙ] [CoefficientSemifield ℚ']
  (φ : CoefficientSemifieldHom ℙ ℚ') (D : AddendumExchangeData K ℙ)

/-- Push extended exchange data forward along a `CoefficientSemifieldHom ℙ ℚ'`. -/
noncomputable def map : AddendumExchangeData K ℚ' where
  d := D.d
  d_pos := D.d_pos
  z k s := MonoidAlgebra.mapDomain φ (D.z k s)
  reciprocal k := isReciprocalCoeffs_map (MonoidAlgebra.mapDomainRingHom ℕ φ.toMonoidHom)
    (D.reciprocal k)
/-- Definitional unfolding of `AddendumExchangeData.map`. -/
theorem map_def : D.map φ = ⟨D.d, D.d_pos, fun k s ↦ MonoidAlgebra.mapDomain φ (D.z k s),
    fun k ↦ isReciprocalCoeffs_map (MonoidAlgebra.mapDomainRingHom ℕ φ.toMonoidHom)
      (D.reciprocal k)⟩ := rfl
/-- Degree tuple of `D.map φ` equals `D.d`. -/
@[simp, grind =] theorem map_d : (D.map φ).d = D.d := rfl
/-- Extended coefficients of `D.map φ` are `MonoidAlgebra.mapDomain φ (D.z k s)`. -/
@[simp, grind =] theorem map_z (k : K) (s : Fin (D.d k + 1)) :
    (D.map φ).z k s = MonoidAlgebra.mapDomain φ (D.z k s) := rfl
/-- Projected coefficients of `D.map φ` equal `SemifieldAdjoinZero.mapHom φ (D.tildeZ k s)`. -/
@[simp, grind =] theorem tildeZ_map (k : K) (s : Fin (D.d k + 1)) :
    (D.map φ).tildeZ k s = SemifieldAdjoinZero.mapHom φ (D.tildeZ k s) :=
  (mapHom_semifieldTilde φ (D.z k s)).symm
end Map

/-- Degree-two extended exchange data with natural scalar middle entry $z_{k, 1} = c \cdot 1$. -/
noncomputable def gyodaDegreeTwo (K ℙ : Type*) [CoefficientSemifield ℙ] (c : ℕ) :
    AddendumExchangeData K ℙ where
  d _ := 2
  d_pos _ := Nat.succ_pos 1
  z _ := ![1, (c : MonoidAlgebra ℕ ℙ), 1]
  reciprocal _ := ⟨rfl, rfl, fun s ↦ by fin_cases s <;> rfl⟩

/-- Degree-two extended exchange data with arbitrary vertex-dependent scalar entries `a k : ℕ`. -/
noncomputable def gyodaWeightedDegreeTwo {K : Type*} (ℙ : Type*) [CoefficientSemifield ℙ]
    (a : K → ℕ) : AddendumExchangeData K ℙ where
  d _ := 2
  d_pos _ := Nat.succ_pos 1
  z k := ![1, (a k : MonoidAlgebra ℕ ℙ), 1]
  reciprocal _ := ⟨rfl, rfl, fun s ↦ by fin_cases s <;> rfl⟩
/-- Degree field of `gyodaWeightedDegreeTwo`. -/
@[simp, grind =] theorem gyodaWeightedDegreeTwo_d {K : Type*} (ℙ : Type*) [CoefficientSemifield ℙ]
    (a : K → ℕ) (k : K) : (gyodaWeightedDegreeTwo ℙ a).d k = 2 := rfl
/-- Coefficient vector field of `gyodaWeightedDegreeTwo`. -/
@[simp, grind =] theorem gyodaWeightedDegreeTwo_z {K : Type*} (ℙ : Type*) [CoefficientSemifield ℙ]
    (a : K → ℕ) (k : K) :
    (gyodaWeightedDegreeTwo ℙ a).z k = ![1, (a k : MonoidAlgebra ℕ ℙ), 1] := rfl
end AddendumExchangeData

section AddendumYDenom
variable {K ℙ ℚ' : Type*} [CoefficientSemifield ℙ] [CoefficientSemifield ℚ']
  (D : AddendumExchangeData K ℙ)

/-- The semifield denominator sum in `SemifieldAdjoinZero ℙ` is always nonzero. -/
theorem addendumYDenom_sum_ne_zero (y : K → ℙ) (k : K) (ε : ℤ) :
    (∑ s : Fin (D.d k + 1), D.tildeZ k s * SemifieldAdjoinZero.of (y k ^ (ε * (s.1 : ℤ)))) ≠ 0 :=
  SemifieldAdjoinZero.sum_ne_zero_of_exists_ne_zero ⟨0, Finset.mem_univ 0, by simp⟩

/-- Denominator $\bigoplus_{s=0}^{d_k} \tilde z_{k, s} y_k^{\varepsilon s} \in \mathbb{P}$. -/
noncomputable def addendumYDenom (y : K → ℙ) (k : K) (ε : ℤ) : ℙ :=
  (∑ s : Fin (D.d k + 1),
    D.tildeZ k s * SemifieldAdjoinZero.of (y k ^ (ε * (s.1 : ℤ)))).toSemifield
      (addendumYDenom_sum_ne_zero D y k ε)
/-- Definitional unfolding of `addendumYDenom`. -/
theorem addendumYDenom_def (y : K → ℙ) (k : K) (ε : ℤ) :
    addendumYDenom D y k ε = (∑ s : Fin (D.d k + 1),
      D.tildeZ k s * SemifieldAdjoinZero.of (y k ^ (ε * (s.1 : ℤ)))).toSemifield
        (addendumYDenom_sum_ne_zero D y k ε) := rfl
/-- Embedding `addendumYDenom D y k ε` into `SemifieldAdjoinZero ℙ` recovers the finite sum. -/
@[simp, grind =] theorem of_addendumYDenom (y : K → ℙ) (k : K) (ε : ℤ) :
    SemifieldAdjoinZero.of (addendumYDenom D y k ε) =
      ∑ s : Fin (D.d k + 1), D.tildeZ k s * SemifieldAdjoinZero.of (y k ^ (ε * (s.1 : ℤ))) :=
  SemifieldAdjoinZero.of_toSemifield _ _

/-- Summands with $\tilde z_{k, s} = 0$ are ignored in `addendumYDenom` (`24n2.tex`, line 80). -/
theorem of_addendumYDenom_eq_sum_filter_tildeZ_ne_zero (y : K → ℙ) (k : K) (ε : ℤ)
    [DecidablePred fun s : Fin (D.d k + 1) ↦ D.tildeZ k s ≠ 0] :
    SemifieldAdjoinZero.of (addendumYDenom D y k ε) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (D.d k + 1) ↦ D.tildeZ k s ≠ 0),
        D.tildeZ k s * SemifieldAdjoinZero.of (y k ^ (ε * (s.1 : ℤ))) := by
  rw [of_addendumYDenom]
  exact (Finset.sum_filter_of_ne fun s _ hmul (hzero : D.tildeZ k s = 0) ↦
    hmul (by rw [hzero, zero_mul])).symm

/-- Equivalent zero-summand omission theorem restricting to `{s | D.z k s ≠ 0}`. -/
theorem of_addendumYDenom_eq_sum_filter_z_ne_zero (y : K → ℙ) (k : K) (ε : ℤ)
    [DecidablePred fun s : Fin (D.d k + 1) ↦ D.z k s ≠ 0] :
    SemifieldAdjoinZero.of (addendumYDenom D y k ε) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (D.d k + 1) ↦ D.z k s ≠ 0),
        D.tildeZ k s * SemifieldAdjoinZero.of (y k ^ (ε * (s.1 : ℤ))) := by
  classical
  rw [of_addendumYDenom_eq_sum_filter_tildeZ_ne_zero]
  exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

/-- Sign-reversal identity
`addendumYDenom D y k (-ε) = y k ^ (-ε * d_k) * addendumYDenom D y k ε`. -/
theorem addendumYDenom_neg (y : K → ℙ) (k : K) (ε : ℤ) :
    addendumYDenom D y k (-ε) = y k ^ (-ε * (D.d k : ℤ)) * addendumYDenom D y k ε := by
  apply SemifieldAdjoinZero.of_injective
  rw [of_addendumYDenom, ← SemifieldAdjoinZero.of_mul, of_addendumYDenom, Finset.mul_sum,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 ≤ D.d k := Nat.le_of_lt_succ s.2
  have hrev : (s.rev.1 : ℤ) = (D.d k : ℤ) - (s.1 : ℤ) := by simp only [Fin.val_rev]; omega
  have hexp : -ε * (s.rev.1 : ℤ) = -ε * (D.d k : ℤ) + ε * (s.1 : ℤ) := by rw [hrev]; ring
  rw [Fin.revPerm_apply, D.tildeZ_rev, hexp, zpow_add, ← SemifieldAdjoinZero.of_mul, mul_left_comm]

/-- Reciprocal sign-reversal identity at `ε = -1` for `addendumYDenom`. -/
theorem addendumYDenom_neg_one (y : K → ℙ) (k : K) :
    addendumYDenom D y k (-1) = y k ^ (-(D.d k : ℤ)) * addendumYDenom D y k 1 := by
  simpa using addendumYDenom_neg D y k 1

/-- Inverting `y k` flips the sign `ε` in `addendumYDenom`. -/
theorem addendumYDenom_of_inv {y y' : K → ℙ} {k : K} (hy' : y' k = (y k)⁻¹) (ε : ℤ) :
    addendumYDenom D y' k ε = addendumYDenom D y k (-ε) := by
  apply SemifieldAdjoinZero.of_injective; rw [of_addendumYDenom, of_addendumYDenom]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hy', inv_zpow, ← zpow_neg, neg_mul]

/-- When `D.d k = 1`, reciprocity gives `addendumYDenom D y k 1 = 1 + y k`. -/
theorem addendumYDenom_eq_one_add (y : K → ℙ) {k : K} (hd : D.d k = 1) :
    addendumYDenom D y k 1 = 1 + y k := by
  apply SemifieldAdjoinZero.of_injective; rw [of_addendumYDenom, ← SemifieldAdjoinZero.of_add]
  let e : Fin 2 ≃ Fin (D.d k + 1) := finCongr (by omega)
  have he0 : e 0 = 0 := Fin.ext rfl
  have he1 : e 1 = ⟨D.d k, Nat.lt_succ_self (D.d k)⟩ := Fin.ext (by simp [e, hd])
  rw [← Equiv.sum_comp e, Fin.sum_univ_two, he0, he1, D.tildeZ_zero, D.tildeZ_last]; simp [hd]

/-- Equivariance of `addendumYDenom` along a `CoefficientSemifieldHom`. -/
@[simp, grind =] theorem map_addendumYDenom (φ : CoefficientSemifieldHom ℙ ℚ') (y : K → ℙ) (k : K)
    (ε : ℤ) : φ (addendumYDenom D y k ε) = addendumYDenom (D.map φ) (φ ∘ y) k ε := by
  apply SemifieldAdjoinZero.of_injective
  have h := congr_arg (SemifieldAdjoinZero.mapHom φ) (of_addendumYDenom D y k ε)
  rw [SemifieldAdjoinZero.mapHom_of, map_sum] at h; rw [h, of_addendumYDenom]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [map_mul, SemifieldAdjoinZero.mapHom_of, D.tildeZ_map, Function.comp_apply, map_zpow]
end AddendumYDenom

end Papers.arxiv_2406_07582
