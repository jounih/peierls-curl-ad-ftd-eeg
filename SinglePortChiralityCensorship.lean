/-
  SinglePortChiralityCensorship.lean — Standalone Machine-Checked Lean 4.36.0 Certification
  =========================================================================================
  Zero Mathlib dependencies, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`,
  ZERO `@[extern]` (uses only Lean 4 standard kernel axioms `propext`, `Quot.sound`,
  and `Classical.choice`, audited via `#print axioms` at the end of this file).

  Certifies the **Exact Single-Port Chirality Censorship Theorem (Lanczos Tree-Gauge
  Obstruction)** over ANY commutative ring `R` (witnessed on `Int` and `CInt = Complex Int`),
  verified via `lake build` (`warningAsError = true`) and
  `lake env leanchecker --fresh SinglePortChiralityCensorship`:

    1. **Single-Port Moment & Lanczos Tree Invariance (`single_port_moment_censorship`):**
       For ANY `(n+1) × (n+1)` matrix `H` over any `CommRing R` and ANY `k : Nat`,
         `((Hᵀ)^k) 0 0 = (H^k) 0 0`.
       Hence reversing bulk chirality / magnetic flux (`H ↦ Hᵀ`) preserves every single-port
       moment `(H^k)_{0,0}` over any commutative ring `R` (and for real-symmetric or
       complex-Hermitian matrices, preserves the 1D Lanczos tridiagonal chain).

    2. **Arbitrary Asymmetric Active 1-Port Control Censorship (`active_1port_control_censored`):**
       For ANY finite list of arbitrary asymmetric active control steps
       `steps : List (R × R × R)` defining
         `U(H) = ∏_j (a_j H + b_j I + u_j P_0)`
       where `P_0 = |0⟩⟨0|` is the rank-1 boundary port projector, the `(0, 0)` return
       amplitude satisfies
         `(U(Hᵀ)) 0 0 = (U(H)) 0 0`
       identically — even when pulse strengths `u_j` and step weights `a_j, b_j` are
       completely asymmetric (`u_1 ≠ u_m`).

    3. **Arbitrary Entangled-Ancilla Quantum Circuit Censorship (`entangled_ancilla_1port_censored`):**
       For ANY ancilla dimension `d : Nat` and ANY arbitrary sequence of coupled bulk+ancilla
       gates `G_j(H) = a_j (H ⊗ I_d) + (I ⊗ B_j) + (P_0 ⊗ V_j)` (with arbitrary non-commuting
       ancilla operators `B_j, V_j : Mat d R`), the entire `d × d` reduced ancilla operator
       block `Π_0(∏_j G_j(H))` at bulk port `0` is identically equal for `H` and `Hᵀ`:
         `portAncillaBlock (ancillaCircuit Hᵀ steps) = portAncillaBlock (ancillaCircuit H steps)`.

    4. **Constructive Rank-2 (2-Port / 1-Cochain) Separation Witness (`chiral_triangle_2port_breaks_censorship`):**
       On the concrete `3 × 3` complex Hermitian chiral triangle `chiralTriangleH` over `CInt`
       with purely real port link `(0, 1)` and distant magnetic flux `i` on `(1, 2)`:
         * `chiralTriangleH` is Hermitian (`cMatAdjoint H = H`),
         * ALL 1-port moments, active 1-port drives, and entangled-ancilla circuits at port `0`
           are identically blind (`=`), YET
         * A rank-2 (2-port / 1-cochain) boundary `{0, 1}` immediately separates `H` from `Hᵀ`
           at order 2: `(H^2)_{0, 1} = ⟨0, -1⟩ ≠ ⟨0, +1⟩ = ((Hᵀ)^2)_{0, 1}`!
-/

namespace SinglePortChiralityCensorship

-- ============================================================================
-- 1. MINIMAL COMMUTATIVE RING (ZERO MATHLIB, ZERO CUSTOM AXIOMS)
-- ============================================================================

class CommRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_comm : ∀ a b : R, add a b = add b a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : R, mul one a = a
  mul_one : ∀ a : R, mul a one = a
  mul_comm : ∀ a b : R, mul a b = mul b a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)

section RingOps

variable {R : Type} [CommRing R]

local notation "𝟎" => CommRing.zero
local notation "𝟏" => CommRing.one
local infixl:65 " ⊞ " => CommRing.add
local infixl:70 " ⊠ " => CommRing.mul
local prefix:75 "⊖" => CommRing.neg

theorem add_right_neg (a : R) : a ⊞ (⊖a) = 𝟎 := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem add_left_cancel {a b c : R} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (CommRing.add (⊖a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a ⊠ 𝟎 = 𝟎 := by
  have h : a ⊠ 𝟎 ⊞ a ⊠ 𝟎 = a ⊠ 𝟎 ⊞ 𝟎 := by
    rw [← CommRing.left_distrib, CommRing.add_zero, CommRing.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 𝟎 ⊠ a = 𝟎 := by
  rw [CommRing.mul_comm, mul_zero]

-- ============================================================================
-- 2. FINITE SUMS OVER `Fin n`
-- ============================================================================

def finSum : (n : Nat) → (Fin n → R) → R
  | 0, _ => 𝟎
  | n + 1, f => finSum n (fun i => f i.castSucc) ⊞ f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (𝟎 : R)) = 𝟎 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, CommRing.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum n (fun i => f i ⊞ g i) = finSum n f ⊞ finSum n g := by
  induction n with
  | zero => simp only [finSum, CommRing.add_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [CommRing.add_assoc, ← CommRing.add_assoc (finSum n (fun i => g i.castSucc)),
        CommRing.add_comm (finSum n (fun i => g i.castSucc)) (f (Fin.last n)),
        CommRing.add_assoc (f (Fin.last n)), ← CommRing.add_assoc]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    c ⊠ finSum n f = finSum n (fun i => c ⊠ f i) := by
  induction n with
  | zero => exact mul_zero c
  | succ n ih =>
    simp only [finSum, CommRing.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    finSum n f ⊠ c = finSum n (fun i => f i ⊠ c) := by
  induction n with
  | zero => exact zero_mul c
  | succ n ih =>
    simp only [finSum, CommRing.right_distrib, ih]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → R) :
    finSum n (fun i => if i = k then f i else 𝟎) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 𝟎) = 𝟎 := by
        rw [finSum_congr (g := fun _ => (𝟎 : R))]
        · exact finSum_zero n
        · intro i
          have hne : i.castSucc ≠ Fin.last n := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne]
      rw [h0, CommRing.zero_add]
      simp
    · have hlt : k.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h =>
        hk (Fin.ext h))
      let k' : Fin n := ⟨k.val, hlt⟩
      have hk_eq : k'.castSucc = k := Fin.ext rfl
      have hlast : Fin.last n ≠ k := fun h => hk h.symm
      simp only [hlast, ite_false, CommRing.add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = k then f i.castSucc else 𝟎) =
          finSum n (fun i : Fin n => if i = k' then f i.castSucc else 𝟎) := by
        apply finSum_congr
        intro i
        have hiff : (i.castSucc = k) ↔ (i = k') := by
          constructor
          · intro hi
            apply Fin.ext
            exact congrArg (fun x : Fin (n + 1) => x.val) hi
          · intro hi
            subst hi
            exact hk_eq
        by_cases h : i = k'
        · subst h; simp [hk_eq]
        · have h1 : i.castSucc ≠ k := fun hi => h (hiff.mp hi)
          simp [h, h1]
      rw [hcongr, ih k' (fun i => f i.castSucc), hk_eq]

-- ============================================================================
-- 3. MATRICES, POWERS, TRANSPOSE & RANK-1 PORT PROJECTOR
-- ============================================================================

abbrev Mat (n : Nat) (R : Type) := Fin n → Fin n → R

def matId (n : Nat) : Mat n R := fun i j => if i = j then 𝟏 else 𝟎

def matAdd {n : Nat} (A B : Mat n R) : Mat n R := fun i j => A i j ⊞ B i j

def matScale {n : Nat} (c : R) (A : Mat n R) : Mat n R := fun i j => c ⊠ A i j

def matMul {n : Nat} (A B : Mat n R) : Mat n R :=
  fun i j => finSum n (fun k => A i k ⊠ B k j)

def matTrans {n : Nat} (A : Mat n R) : Mat n R := fun i j => A j i

def matPow {n : Nat} (A : Mat n R) : Nat → Mat n R
  | 0 => matId n
  | k + 1 => matMul A (matPow A k)

theorem matMul_assoc {n : Nat} (A B C : Mat n R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : finSum n (fun k => finSum n (fun l => A i l ⊠ B l k) ⊠ C k j) =
      finSum n (fun k => finSum n (fun l => (A i l ⊠ B l k) ⊠ C k j)) := by
    apply finSum_congr
    intro k
    exact finSum_mul_right (fun l => A i l ⊠ B l k) (C k j)
  rw [h1, finSum_comm]
  apply finSum_congr
  intro l
  rw [finSum_mul_left]
  apply finSum_congr
  intro k
  exact CommRing.mul_assoc (A i l) (B l k) (C k j)

theorem matId_mul {n : Nat} (A : Mat n R) : matMul (matId n) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : finSum n (fun k => (if i = k then 𝟏 else 𝟎) ⊠ A k j) =
      finSum n (fun k => if k = i then A k j else 𝟎) := by
    apply finSum_congr
    intro k
    by_cases hki : k = i
    · subst hki; simp [CommRing.one_mul]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hik, hki, zero_mul]
  rw [h, finSum_ite_eq i (fun k => A k j)]

theorem mul_matId {n : Nat} (A : Mat n R) : matMul A (matId n) = A := by
  funext i j
  simp only [matMul, matId]
  have h : finSum n (fun k => A i k ⊠ (if k = j then 𝟏 else 𝟎)) =
      finSum n (fun k => if k = j then A i k else 𝟎) := by
    apply finSum_congr
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [CommRing.mul_one]
    · simp [hkj, mul_zero]
  rw [h, finSum_ite_eq j (fun k => A i k)]

theorem matMul_add_left {n : Nat} (A B C : Mat n R) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro k
  exact CommRing.right_distrib (A i k) (B i k) (C k j)

theorem matMul_add_right {n : Nat} (A B C : Mat n R) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro k
  exact CommRing.left_distrib (A i k) (B k j) (C k j)

theorem matMul_scale_left {n : Nat} (c : R) (A B : Mat n R) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [finSum_mul_left]
  apply finSum_congr
  intro k
  exact CommRing.mul_assoc c (A i k) (B k j)

theorem matMul_scale_right {n : Nat} (A : Mat n R) (c : R) (B : Mat n R) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  simp only [matMul, matScale]
  rw [finSum_mul_left]
  apply finSum_congr
  intro k
  rw [← CommRing.mul_assoc, CommRing.mul_comm (A i k) c, CommRing.mul_assoc]

theorem matTrans_id (n : Nat) : matTrans (matId n : Mat n R) = matId n := by
  funext i j
  simp only [matTrans, matId]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := fun heq => h heq.symm
    simp [h, h']

theorem matTrans_mul {n : Nat} (A B : Mat n R) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  apply finSum_congr
  intro k
  exact CommRing.mul_comm (A j k) (B k i)

theorem matPow_comm_self {n : Nat} (A : Mat n R) (k : Nat) :
    matMul A (matPow A k) = matMul (matPow A k) A := by
  induction k with
  | zero =>
    simp only [matPow, mul_matId, matId_mul]
  | succ k ih =>
    simp only [matPow]
    rw [matMul_assoc, ← ih]

theorem matTrans_pow {n : Nat} (A : Mat n R) (k : Nat) :
    matTrans (matPow A k) = matPow (matTrans A) k := by
  induction k with
  | zero => exact matTrans_id n
  | succ k ih =>
    simp only [matPow]
    rw [matTrans_mul, ih, ← matPow_comm_self]

/-- Canonical boundary port index `0 : Fin (n + 1)`. -/
def port0 (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Rank-1 boundary port projector `P_0 = |0⟩⟨0|`. -/
def portProj (n : Nat) : Mat (n + 1) R :=
  fun i j => if i = port0 n ∧ j = port0 n then 𝟏 else 𝟎

theorem portProj_trans (n : Nat) : matTrans (portProj n : Mat (n + 1) R) = portProj n := by
  funext i j
  simp only [matTrans, portProj]
  by_cases hj : j = port0 n
  · by_cases hi : i = port0 n
    · simp [hi, hj]
    · simp [hi, hj]
  · simp [hj]

/-- Key rank-1 factorization: `(A P_0 B)_{i, j} = A_{i, 0} * B_{0, j}`. -/
theorem portProj_mul_entry {n : Nat} (A B : Mat (n + 1) R) (i j : Fin (n + 1)) :
    matMul (matMul A (portProj n)) B i j = A i (port0 n) ⊠ B (port0 n) j := by
  have hAP : ∀ k, matMul A (portProj n) i k = if k = port0 n then A i (port0 n) else 𝟎 := by
    intro k
    simp only [matMul, portProj]
    by_cases hk : k = port0 n
    · subst hk
      have hc : finSum (n + 1) (fun l => A i l ⊠ (if l = port0 n ∧ port0 n = port0 n then 𝟏 else 𝟎)) =
          finSum (n + 1) (fun l => if l = port0 n then A i l else 𝟎) := by
        apply finSum_congr
        intro l
        by_cases hl : l = port0 n
        · simp [hl, CommRing.mul_one]
        · simp [hl, mul_zero]
      rw [hc, finSum_ite_eq (port0 n) (fun l => A i l)]
      simp
    · simp only [hk, ite_false]
      rw [finSum_congr (g := fun _ => (𝟎 : R))]
      · exact finSum_zero (n + 1)
      · intro l
        simp [mul_zero]
  change finSum (n + 1) (fun k => matMul A (portProj n) i k ⊠ B k j) = A i (port0 n) ⊠ B (port0 n) j
  have hc2 : finSum (n + 1) (fun k => matMul A (portProj n) i k ⊠ B k j) =
      finSum (n + 1) (fun k => if k = port0 n then A i (port0 n) ⊠ B k j else 𝟎) := by
    apply finSum_congr
    intro k
    rw [hAP k]
    by_cases hk : k = port0 n
    · simp [hk]
    · simp [hk, zero_mul]
  rw [hc2, finSum_ite_eq (port0 n) (fun k => A i (port0 n) ⊠ B k j)]

theorem portProj_sandwich_00 {n : Nat} (A B : Mat (n + 1) R) :
    matMul (matMul A (portProj n)) B (port0 n) (port0 n) =
    A (port0 n) (port0 n) ⊠ B (port0 n) (port0 n) :=
  portProj_mul_entry A B (port0 n) (port0 n)

-- ============================================================================
-- 4. THEOREM 1: SINGLE-PORT MOMENT & LANCZOS TREE INVARIANCE
-- ============================================================================

/-- Every single-port moment `⟨0|H^k|0⟩` is identically invariant under chirality
    reversal `H ↦ Hᵀ`. Consequently `H` and `Hᵀ` produce the exact same 1D Lanczos chain. -/
theorem single_port_moment_censorship {n : Nat} (H : Mat (n + 1) R) (k : Nat) :
    matPow (matTrans H) k (port0 n) (port0 n) = matPow H k (port0 n) (port0 n) := by
  rw [← matTrans_pow H k]
  rfl

-- ============================================================================
-- 5. THEOREM 2: ARBITRARY ASYMMETRIC ACTIVE 1-PORT CONTROL CENSORSHIP
-- ============================================================================

/-- One active 1-port evolution gate `a • H + b • I + u • P_0`. -/
def active1PortStep {n : Nat} (H : Mat (n + 1) R) (step : R × R × R) : Mat (n + 1) R :=
  let (a, b, u) := step
  matAdd (matAdd (matScale a H) (matScale b (matId (n + 1)))) (matScale u (portProj n))

/-- Arbitrary asymmetric active 1-port pulse train `∏_j (a_j H + b_j I + u_j P_0)`. -/
def active1PortTrain {n : Nat} (H : Mat (n + 1) R) : List (R × R × R) → Mat (n + 1) R
  | [] => matId (n + 1)
  | s :: rest => matMul (active1PortStep H s) (active1PortTrain H rest)

/-- Master inductive invariant: `(H^k · active1PortTrain H steps)_{0, 0}` is identically
    invariant under `H ↦ Hᵀ` for ALL `k : Nat` and ALL asymmetric pulse lists `steps`. -/
theorem active_1port_shifted_censored {n : Nat} (H : Mat (n + 1) R) (steps : List (R × R × R)) :
    ∀ k : Nat,
      matMul (matPow (matTrans H) k) (active1PortTrain (matTrans H) steps) (port0 n) (port0 n) =
      matMul (matPow H k) (active1PortTrain H steps) (port0 n) (port0 n) := by
  induction steps with
  | nil =>
    intro k
    simp only [active1PortTrain, mul_matId]
    exact single_port_moment_censorship H k
  | cons s rest ih =>
    rcases s with ⟨a, b, u⟩
    intro k
    have hexp : ∀ M : Mat (n + 1) R,
        matMul (matPow M k) (active1PortTrain M ((a, b, u) :: rest)) (port0 n) (port0 n) =
        (a ⊠ matMul (matPow M (k + 1)) (active1PortTrain M rest) (port0 n) (port0 n) ⊞
         b ⊠ matMul (matPow M k) (active1PortTrain M rest) (port0 n) (port0 n)) ⊞
        u ⊠ (matPow M k (port0 n) (port0 n) ⊠
             active1PortTrain M rest (port0 n) (port0 n)) := by
      intro M
      simp only [active1PortTrain, active1PortStep]
      rw [← matMul_assoc, matMul_add_right, matMul_add_right,
          matMul_scale_right, matMul_scale_right, matMul_scale_right,
          matMul_add_left, matMul_add_left,
          matMul_scale_left, matMul_scale_left, matMul_scale_left]
      have hpow : matMul (matPow M k) M = matPow M (k + 1) := by
        rw [← matPow_comm_self M k]; rfl
      rw [hpow, mul_matId]
      change (a ⊠ matMul (matPow M (k + 1)) (active1PortTrain M rest) (port0 n) (port0 n) ⊞
              b ⊠ matMul (matPow M k) (active1PortTrain M rest) (port0 n) (port0 n)) ⊞
             u ⊠ matMul (matMul (matPow M k) (portProj n)) (active1PortTrain M rest) (port0 n) (port0 n) = _
      rw [portProj_sandwich_00 (matPow M k) (active1PortTrain M rest)]
    rw [hexp (matTrans H), hexp H]
    have h0 : active1PortTrain (matTrans H) rest (port0 n) (port0 n) =
        active1PortTrain H rest (port0 n) (port0 n) := by
      have h := ih 0
      simp only [matPow, matId_mul] at h
      exact h
    rw [ih (k + 1), ih k, single_port_moment_censorship H k, h0]

/-- **Flagship Theorem 2 (Active 1-Port Chirality Censorship):**
    For EVERY arbitrary asymmetric sequence of active pulses `steps` at port `0`, the
    `(0, 0)` amplitude is identically equal for `H` and `Hᵀ`. -/
theorem active_1port_control_censored {n : Nat} (H : Mat (n + 1) R) (steps : List (R × R × R)) :
    active1PortTrain (matTrans H) steps (port0 n) (port0 n) =
    active1PortTrain H steps (port0 n) (port0 n) := by
  have h := active_1port_shifted_censored H steps 0
  simp only [matPow, matId_mul] at h
  exact h

-- ============================================================================
-- 6. THEOREM 3: ENTANGLED-ANCILLA QUANTUM CIRCUIT CENSORSHIP (ARBITRARY DIM d)
-- ============================================================================

/-- Coupled bulk (`Fin (n+1)`) × ancilla (`Fin d`) operator. -/
abbrev CompMat (n d : Nat) (R : Type) := Fin (n + 1) → Fin d → Fin (n + 1) → Fin d → R

def compId (n d : Nat) : CompMat n d R :=
  fun i r j s => if i = j ∧ r = s then 𝟏 else 𝟎

def compAdd {n d : Nat} (X Y : CompMat n d R) : CompMat n d R :=
  fun i r j s => X i r j s ⊞ Y i r j s

def compKron {n d : Nat} (A : Mat (n + 1) R) (B : Mat d R) : CompMat n d R :=
  fun i r j s => A i j ⊠ B r s

def compMul {n d : Nat} (X Y : CompMat n d R) : CompMat n d R :=
  fun i r j s =>
    finSum (n + 1) (fun k => finSum d (fun t => X i r k t ⊠ Y k t j s))

/-- Reduced `d × d` ancilla operator block at bulk port `|0⟩⟨0|`. -/
def portAncillaBlock {n d : Nat} (X : CompMat n d R) : Mat d R :=
  fun r s => X (port0 n) r (port0 n) s

theorem compMul_id_right {n d : Nat} (X : CompMat n d R) :
    compMul X (compId n d) = X := by
  funext i r j s
  simp only [compMul, compId]
  have hinner : ∀ k, finSum d (fun t => X i r k t ⊠ (if k = j ∧ t = s then 𝟏 else 𝟎)) =
      if k = j then X i r k s else 𝟎 := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      have hc : finSum d (fun t => X i r k t ⊠ (if k = k ∧ t = s then 𝟏 else 𝟎)) =
          finSum d (fun t => if t = s then X i r k t else 𝟎) := by
        apply finSum_congr
        intro t
        by_cases hts : t = s
        · simp [hts, CommRing.mul_one]
        · simp [hts, mul_zero]
      rw [hc, finSum_ite_eq s (fun t => X i r k t)]
      simp
    · simp only [hkj, ite_false]
      rw [finSum_congr (g := fun _ => (𝟎 : R))]
      · exact finSum_zero d
      · intro t
        simp [mul_zero]
  have hc2 : finSum (n + 1) (fun k => finSum d (fun t => X i r k t ⊠ (if k = j ∧ t = s then 𝟏 else 𝟎))) =
      finSum (n + 1) (fun k => if k = j then X i r k s else 𝟎) :=
    finSum_congr hinner
  rw [hc2, finSum_ite_eq j (fun k => X i r k s)]

theorem compMul_kron_left_assoc {n d : Nat} (A B : Mat (n + 1) R) (C D : Mat d R) :
    compMul (compKron A C) (compKron B D) = compKron (matMul A B) (matMul C D) := by
  funext i r j s
  simp only [compMul, compKron, matMul]
  have h1 : finSum (n + 1) (fun k => finSum d (fun t => (A i k ⊠ C r t) ⊠ (B k j ⊠ D t s))) =
      finSum (n + 1) (fun k => (A i k ⊠ B k j) ⊠ finSum d (fun t => C r t ⊠ D t s)) := by
    apply finSum_congr
    intro k
    rw [finSum_mul_left]
    apply finSum_congr
    intro t
    rw [CommRing.mul_assoc, ← CommRing.mul_assoc (C r t) (B k j) (D t s),
        CommRing.mul_comm (C r t) (B k j), CommRing.mul_assoc (B k j) (C r t) (D t s),
        ← CommRing.mul_assoc]
  rw [h1, ← finSum_mul_right]

theorem compMul_assoc_kron {n d : Nat} (A : Mat (n + 1) R) (C : Mat d R)
    (X Y : CompMat n d R) :
    compMul (compKron A C) (compMul X Y) = compMul (compMul (compKron A C) X) Y := by
  funext i r j s
  simp only [compMul, compKron]
  have hL : finSum (n + 1) (fun k => finSum d (fun t => (A i k ⊠ C r t) ⊠
        finSum (n + 1) (fun l => finSum d (fun u => X k t l u ⊠ Y l u j s)))) =
      finSum (n + 1) (fun k => finSum (n + 1) (fun l => finSum d (fun t => finSum d (fun u =>
        ((A i k ⊠ C r t) ⊠ X k t l u) ⊠ Y l u j s)))) := by
    apply finSum_congr
    intro k
    have hinner : finSum d (fun t => (A i k ⊠ C r t) ⊠
          finSum (n + 1) (fun l => finSum d (fun u => X k t l u ⊠ Y l u j s))) =
        finSum d (fun t => finSum (n + 1) (fun l => finSum d (fun u =>
          ((A i k ⊠ C r t) ⊠ X k t l u) ⊠ Y l u j s))) := by
      apply finSum_congr
      intro t
      rw [finSum_mul_left]
      apply finSum_congr
      intro l
      rw [finSum_mul_left]
      apply finSum_congr
      intro u
      exact (CommRing.mul_assoc (A i k ⊠ C r t) (X k t l u) (Y l u j s)).symm
    rw [hinner, finSum_comm]
  have hR : finSum (n + 1) (fun l => finSum d (fun u =>
        finSum (n + 1) (fun k => finSum d (fun t => (A i k ⊠ C r t) ⊠ X k t l u)) ⊠ Y l u j s)) =
      finSum (n + 1) (fun l => finSum (n + 1) (fun k => finSum d (fun t => finSum d (fun u =>
        ((A i k ⊠ C r t) ⊠ X k t l u) ⊠ Y l u j s)))) := by
    apply finSum_congr
    intro l
    have hinner : finSum d (fun u =>
          finSum (n + 1) (fun k => finSum d (fun t => (A i k ⊠ C r t) ⊠ X k t l u)) ⊠ Y l u j s) =
        finSum d (fun u => finSum (n + 1) (fun k => finSum d (fun t =>
          ((A i k ⊠ C r t) ⊠ X k t l u) ⊠ Y l u j s))) := by
      apply finSum_congr
      intro u
      rw [finSum_mul_right]
      apply finSum_congr
      intro k
      exact finSum_mul_right (fun t => (A i k ⊠ C r t) ⊠ X k t l u) (Y l u j s)
    rw [hinner, finSum_comm]
    apply finSum_congr
    intro k
    exact finSum_comm (fun u t => ((A i k ⊠ C r t) ⊠ X k t l u) ⊠ Y l u j s)
  rw [hL, hR, finSum_comm]

theorem compMul_add_right {n d : Nat} (X Y Z : CompMat n d R) :
    compMul X (compAdd Y Z) = compAdd (compMul X Y) (compMul X Z) := by
  funext i r j s
  simp only [compMul, compAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro k
  rw [← finSum_add]
  apply finSum_congr
  intro t
  exact CommRing.left_distrib (X i r k t) (Y k t j s) (Z k t j s)

theorem compMul_add_left {n d : Nat} (X Y Z : CompMat n d R) :
    compMul (compAdd X Y) Z = compAdd (compMul X Z) (compMul Y Z) := by
  funext i r j s
  simp only [compMul, compAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro k
  rw [← finSum_add]
  apply finSum_congr
  intro t
  exact CommRing.right_distrib (X i r k t) (Y i r k t) (Z k t j s)

/-- `Π_0((I ⊗ B) · X) = B · Π_0(X)` for any ancilla matrix `B`. -/
theorem portAncilla_id_kron {n d : Nat} (B : Mat d R) (X : CompMat n d R) :
    portAncillaBlock (compMul (compKron (matId (n + 1)) B) X) =
    matMul B (portAncillaBlock X) := by
  funext r s
  simp only [portAncillaBlock, compMul, compKron, matId, matMul]
  have hinner : ∀ k, finSum d (fun t => ((if port0 n = k then 𝟏 else 𝟎) ⊠ B r t) ⊠ X k t (port0 n) s) =
      if k = port0 n then finSum d (fun t => B r t ⊠ X k t (port0 n) s) else 𝟎 := by
    intro k
    by_cases hk : k = port0 n
    · subst hk
      simp [CommRing.one_mul]
    · have hk' : port0 n ≠ k := fun h => hk h.symm
      simp only [hk, ite_false]
      rw [finSum_congr (g := fun _ => (𝟎 : R))]
      · exact finSum_zero d
      · intro t; simp [hk', zero_mul]
  rw [finSum_congr hinner,
      finSum_ite_eq (port0 n) (fun k => finSum d (fun t => B r t ⊠ X k t (port0 n) s))]

/-- Key rank-1 ancilla factorization:
    `Π_0((A P_0 ⊗ V) · X) = A_{0, 0} • (V · Π_0(X))`. -/
theorem portAncilla_portProj_kron {n d : Nat} (A : Mat (n + 1) R) (V : Mat d R)
    (X : CompMat n d R) :
    portAncillaBlock (compMul (compKron (matMul A (portProj n)) V) X) =
    matScale (A (port0 n) (port0 n)) (matMul V (portAncillaBlock X)) := by
  funext r s
  simp only [portAncillaBlock, compMul, compKron, matScale, matMul]
  have hAP : ∀ k, matMul A (portProj n) (port0 n) k =
      if k = port0 n then A (port0 n) (port0 n) else 𝟎 := by
    intro k
    simp only [matMul, portProj]
    by_cases hk : k = port0 n
    · subst hk
      have hc : finSum (n + 1) (fun l => A (port0 n) l ⊠ (if l = port0 n ∧ port0 n = port0 n then 𝟏 else 𝟎)) =
          finSum (n + 1) (fun l => if l = port0 n then A (port0 n) l else 𝟎) := by
        apply finSum_congr
        intro l
        by_cases hl : l = port0 n
        · simp [hl, CommRing.mul_one]
        · simp [hl, mul_zero]
      rw [hc, finSum_ite_eq (port0 n) (fun l => A (port0 n) l)]
      simp
    · simp only [hk, ite_false]
      rw [finSum_congr (g := fun _ => (𝟎 : R))]
      · exact finSum_zero (n + 1)
      · intro l; simp [mul_zero]
  have hinner : ∀ k, finSum d (fun t => (matMul A (portProj n) (port0 n) k ⊠ V r t) ⊠ X k t (port0 n) s) =
      if k = port0 n then A (port0 n) (port0 n) ⊠ finSum d (fun t => V r t ⊠ X k t (port0 n) s) else 𝟎 := by
    intro k
    rw [hAP k]
    by_cases hk : k = port0 n
    · subst hk
      simp only [ite_true]
      rw [finSum_mul_left]
      apply finSum_congr
      intro t
      exact CommRing.mul_assoc (A (port0 n) (port0 n)) (V r t) (X (port0 n) t (port0 n) s)
    · simp only [hk, ite_false]
      rw [finSum_congr (g := fun _ => (𝟎 : R))]
      · exact finSum_zero d
      · intro t; simp [zero_mul]
  change finSum (n + 1) (fun k => finSum d (fun t => (matMul A (portProj n) (port0 n) k ⊠ V r t) ⊠ X k t (port0 n) s)) =
      A (port0 n) (port0 n) ⊠ finSum d (fun t => V r t ⊠ X (port0 n) t (port0 n) s)
  have htot : finSum (n + 1) (fun k => finSum d (fun t => (matMul A (portProj n) (port0 n) k ⊠ V r t) ⊠ X k t (port0 n) s)) =
      finSum (n + 1) (fun k => if k = port0 n then A (port0 n) (port0 n) ⊠ finSum d (fun t => V r t ⊠ X k t (port0 n) s) else 𝟎) :=
    finSum_congr hinner
  rw [htot,
      finSum_ite_eq (port0 n) (fun k => A (port0 n) (port0 n) ⊠ finSum d (fun t => V r t ⊠ X k t (port0 n) s))]

/-- One coupled bulk × ancilla gate `a (H ⊗ I_d) + (I ⊗ B) + (P_0 ⊗ V)`. -/
def ancillaGate {n d : Nat} (H : Mat (n + 1) R) (g : R × Mat d R × Mat d R) : CompMat n d R :=
  let (a, B, V) := g
  compAdd (compAdd (compKron (matScale a H) (matId d)) (compKron (matId (n + 1)) B))
          (compKron (portProj n) V)

/-- Arbitrary entangled ancilla quantum circuit coupled ONLY through rank-1 port `P_0`. -/
def ancillaCircuit {n d : Nat} (H : Mat (n + 1) R) : List (R × Mat d R × Mat d R) → CompMat n d R
  | [] => compId n d
  | g :: rest => compMul (ancillaGate H g) (ancillaCircuit H rest)

theorem portAncilla_scale_kron {n d : Nat} (a : R) (A : Mat (n + 1) R) (X : CompMat n d R) :
    portAncillaBlock (compMul (compKron (matScale a A) (matId d)) X) =
    matScale a (portAncillaBlock (compMul (compKron A (matId d)) X)) := by
  funext r s
  simp only [portAncillaBlock, compMul, compKron, matScale]
  rw [finSum_mul_left]
  apply finSum_congr
  intro k
  rw [finSum_mul_left]
  apply finSum_congr
  intro t
  rw [CommRing.mul_assoc a (A (port0 n) k) (matId d r t),
      CommRing.mul_assoc a (A (port0 n) k ⊠ matId d r t) (X k t (port0 n) s)]

/-- Master inductive invariant for arbitrary `d`-dimensional entangled ancilla circuits. -/
theorem ancilla_shifted_censored {n d : Nat} (H : Mat (n + 1) R)
    (steps : List (R × Mat d R × Mat d R)) :
    ∀ k : Nat,
      portAncillaBlock (compMul (compKron (matPow (matTrans H) k) (matId d))
        (ancillaCircuit (matTrans H) steps)) =
      portAncillaBlock (compMul (compKron (matPow H k) (matId d))
        (ancillaCircuit H steps)) := by
  induction steps with
  | nil =>
    intro k
    simp only [ancillaCircuit, compMul_id_right]
    funext r s
    simp only [portAncillaBlock, compKron]
    rw [single_port_moment_censorship H k]
  | cons g rest ih =>
    rcases g with ⟨a, B, V⟩
    intro k
    have hexp : ∀ M : Mat (n + 1) R,
        portAncillaBlock (compMul (compKron (matPow M k) (matId d))
          (ancillaCircuit M ((a, B, V) :: rest))) =
        matAdd
          (matAdd
            (matScale a (portAncillaBlock (compMul (compKron (matPow M (k + 1)) (matId d))
              (ancillaCircuit M rest))))
            (matMul B (portAncillaBlock (compMul (compKron (matPow M k) (matId d))
              (ancillaCircuit M rest)))))
          (matScale (matPow M k (port0 n) (port0 n))
            (matMul V (portAncillaBlock (ancillaCircuit M rest)))) := by
      intro M
      simp only [ancillaCircuit, ancillaGate]
      rw [compMul_assoc_kron, compMul_add_right, compMul_add_right,
          compMul_add_left, compMul_add_left]
      have h1 : compMul (compKron (matPow M k) (matId d)) (compKron (matScale a M) (matId d)) =
          compKron (matScale a (matPow M (k + 1))) (matId d) := by
        rw [compMul_kron_left_assoc, matMul_scale_right, matId_mul]
        have hpow : matMul (matPow M k) M = matPow M (k + 1) := by
          rw [← matPow_comm_self M k]; rfl
        rw [hpow]
      have h2 : compMul (compKron (matPow M k) (matId d)) (compKron (matId (n + 1)) B) =
          compMul (compKron (matId (n + 1)) B) (compKron (matPow M k) (matId d)) := by
        rw [compMul_kron_left_assoc, compMul_kron_left_assoc, mul_matId, matId_mul,
            matId_mul, mul_matId]
      have h3 : compMul (compKron (matPow M k) (matId d)) (compKron (portProj n) V) =
          compKron (matMul (matPow M k) (portProj n)) V := by
        rw [compMul_kron_left_assoc, matId_mul]
      rw [h1, h2, h3, ← compMul_assoc_kron]
      funext r s
      change (portAncillaBlock (compMul (compKron (matScale a (matPow M (k + 1))) (matId d)) (ancillaCircuit M rest)) r s ⊞
              portAncillaBlock (compMul (compKron (matId (n + 1)) B)
                (compMul (compKron (matPow M k) (matId d)) (ancillaCircuit M rest))) r s) ⊞
             portAncillaBlock (compMul (compKron (matMul (matPow M k) (portProj n)) V) (ancillaCircuit M rest)) r s = _
      rw [portAncilla_scale_kron, portAncilla_id_kron, portAncilla_portProj_kron]
      rfl
    rw [hexp (matTrans H), hexp H]
    have h0 : portAncillaBlock (ancillaCircuit (matTrans H) rest) =
        portAncillaBlock (ancillaCircuit H rest) := by
      have h := ih 0
      simp only [matPow] at h
      have hid : ∀ X : CompMat n d R,
          portAncillaBlock (compMul (compKron (matId (n + 1)) (matId d)) X) = portAncillaBlock X := by
        intro X
        rw [portAncilla_id_kron, matId_mul]
      rw [hid, hid] at h
      exact h
    rw [ih (k + 1), ih k, single_port_moment_censorship H k, h0]

/-- **Flagship Theorem 3 (Entangled-Ancilla Single-Port Chirality Censorship):**
    For EVERY finite ancilla dimension `d` and EVERY arbitrary sequence of time-dependent
    coupled bulk+ancilla gates attached ONLY to rank-1 port `|0⟩⟨0|`, the entire `d × d`
    reduced ancilla block is identically equal for `H` and `Hᵀ`. -/
theorem entangled_ancilla_1port_censored {n d : Nat} (H : Mat (n + 1) R)
    (steps : List (R × Mat d R × Mat d R)) :
    portAncillaBlock (ancillaCircuit (matTrans H) steps) =
    portAncillaBlock (ancillaCircuit H steps) := by
  have h := ancilla_shifted_censored H steps 0
  simp only [matPow] at h
  have hid : ∀ X : CompMat n d R,
      portAncillaBlock (compMul (compKron (matId (n + 1)) (matId d)) X) = portAncillaBlock X := by
    intro X
    rw [portAncilla_id_kron, matId_mul]
  rw [hid, hid] at h
  exact h

end RingOps

-- ============================================================================
-- 7. CONCRETE INSTANCES (`Int` AND `CInt = Complex Int`) & RANK-2 WITNESS
-- ============================================================================

instance : CommRing Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

structure CInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace CInt

def zero : CInt := ⟨0, 0⟩
def one : CInt := ⟨1, 0⟩
def imUnit : CInt := ⟨0, 1⟩
def add (z w : CInt) : CInt := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : CInt) : CInt := ⟨-z.re, -z.im⟩
def conj (z : CInt) : CInt := ⟨z.re, -z.im⟩
def mul (z w : CInt) : CInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

instance : CommRing CInt where
  zero := zero
  one := one
  add := add
  mul := mul
  neg := neg
  add_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [add, Int.add_assoc]
  zero_add := fun a => by
    cases a; simp only [zero, add, Int.zero_add]
  add_zero := fun a => by
    cases a; simp only [zero, add, Int.add_zero]
  add_comm := fun a b => by
    cases a; cases b; simp only [add, Int.add_comm]
  add_left_neg := fun a => by
    cases a; simp only [zero, add, neg, Int.add_left_neg]
  mul_assoc := fun a b c => by
    cases a; cases b; cases c
    simp only [mul, CInt.mk.injEq]
    constructor <;> grind
  one_mul := fun a => by
    cases a; simp only [one, mul, CInt.mk.injEq]; constructor <;> omega
  mul_one := fun a => by
    cases a; simp only [one, mul, CInt.mk.injEq]; constructor <;> omega
  mul_comm := fun a b => by
    cases a; cases b; simp only [mul, CInt.mk.injEq]
    constructor <;> grind
  left_distrib := fun a b c => by
    cases a; cases b; cases c; simp only [add, mul, CInt.mk.injEq]
    constructor <;> grind
  right_distrib := fun a b c => by
    cases a; cases b; cases c; simp only [add, mul, CInt.mk.injEq]
    constructor <;> grind

end CInt

/-- Hermitian adjoint `(H*)_{i, j} = conj(H_{j, i})` over `CInt`. -/
def cMatAdjoint {n : Nat} (H : Mat n CInt) : Mat n CInt :=
  fun i j => CInt.conj (H j i)

/-- Concrete `3 × 3` Hermitian chiral triangle over `CInt`:
      site 0 —(1)— site 1 —(+i)— site 2 —(1)— site 0.
    The direct port link `(0, 1)` is purely real (`1`), so the magnetic flux lives
    entirely on the distant edge `(1, 2)`! -/
def chiralTriangleH : Mat 3 CInt
  | ⟨0, _⟩, ⟨1, _⟩ => CInt.one
  | ⟨1, _⟩, ⟨0, _⟩ => CInt.one
  | ⟨0, _⟩, ⟨2, _⟩ => CInt.one
  | ⟨2, _⟩, ⟨0, _⟩ => CInt.one
  | ⟨1, _⟩, ⟨2, _⟩ => CInt.imUnit
  | ⟨2, _⟩, ⟨1, _⟩ => CInt.neg CInt.imUnit
  | _, _ => CInt.zero

theorem chiralTriangleH_hermitian : cMatAdjoint chiralTriangleH = chiralTriangleH := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl
  | ⟨2, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl

/-- **Flagship Theorem 4 (Rank-2 Boundary Separation Witness):**
    On the Hermitian chiral triangle `chiralTriangleH`:
      (a) EVERY 1-port moment `(H^k)_{0,0}`, EVERY active 1-port drive, and EVERY
          entangled ancilla circuit at port `0` is identically blind to `H` vs `Hᵀ`, YET
      (b) Opening a rank-2 boundary `{0, 1}` distinguishes `H` from `Hᵀ` in a fixed port
          basis at order 2 (`(H^2)_{0,1} = -i ≠ +i`), and in a gauge-invariant way at order 3
          via `chiral_triangle_2port_gauge_inv_loop` below. -/
theorem chiral_triangle_2port_breaks_censorship :
    (cMatAdjoint chiralTriangleH = chiralTriangleH) ∧
    (∀ k : Nat,
      matPow (matTrans chiralTriangleH) k (port0 2) (port0 2) =
      matPow chiralTriangleH k (port0 2) (port0 2)) ∧
    (∀ steps : List (CInt × CInt × CInt),
      active1PortTrain (matTrans chiralTriangleH) steps (port0 2) (port0 2) =
      active1PortTrain chiralTriangleH steps (port0 2) (port0 2)) ∧
    (∀ (d : Nat) (steps : List (CInt × Mat d CInt × Mat d CInt)),
      portAncillaBlock (ancillaCircuit (matTrans chiralTriangleH) steps) =
      portAncillaBlock (ancillaCircuit chiralTriangleH steps)) ∧
    (matPow chiralTriangleH 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, -1⟩) ∧
    (matPow (matTrans chiralTriangleH) 2 ⟨0, by decide⟩ ⟨1, by decide⟩ = ⟨0, 1⟩) ∧
    (matPow chiralTriangleH 2 ⟨0, by decide⟩ ⟨1, by decide⟩ ≠
     matPow (matTrans chiralTriangleH) 2 ⟨0, by decide⟩ ⟨1, by decide⟩) := by
  refine ⟨chiralTriangleH_hermitian,
          single_port_moment_censorship chiralTriangleH,
          active_1port_control_censored chiralTriangleH,
          fun _ steps => entangled_ancilla_1port_censored chiralTriangleH steps,
          ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- **Flagship Theorem 4b (Gauge-Invariant Order-3 Rank-2 Loop Witness):**
    Because the order-2 off-diagonal entry `(H^2)_{0,1}` changes sign under the local port
    basis gauge `diag(1, -1, 1)`, genuine basis-independent chiral detection on a rank-2 port
    `{0, 1}` begins at order 3 with the closed-loop product `H_{0,1} * (H^2)_{1,0}`.
    On `chiralTriangleH`, `H_{0,1} (H^2)_{1,0} = +i ≠ -i = (Hᵀ)_{0,1} ((Hᵀ)^2)_{1,0}`. -/
theorem chiral_triangle_2port_gauge_inv_loop :
    CInt.mul (chiralTriangleH ⟨0, by decide⟩ ⟨1, by decide⟩)
             (matPow chiralTriangleH 2 ⟨1, by decide⟩ ⟨0, by decide⟩) = ⟨0, 1⟩ ∧
    CInt.mul (matTrans chiralTriangleH ⟨0, by decide⟩ ⟨1, by decide⟩)
             (matPow (matTrans chiralTriangleH) 2 ⟨1, by decide⟩ ⟨0, by decide⟩) = ⟨0, -1⟩ ∧
    CInt.mul (chiralTriangleH ⟨0, by decide⟩ ⟨1, by decide⟩)
             (matPow chiralTriangleH 2 ⟨1, by decide⟩ ⟨0, by decide⟩) ≠
    CInt.mul (matTrans chiralTriangleH ⟨0, by decide⟩ ⟨1, by decide⟩)
             (matPow (matTrans chiralTriangleH) 2 ⟨1, by decide⟩ ⟨0, by decide⟩) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

-- ============================================================================
-- 8. ALL-ORDERS PURE-PHASE PEIERLS GAUGE INVARIANCE
-- ============================================================================
-- Proves over ANY commutative ring `R`, ANY matrix size `n`, ANY port `p`, and
-- ALL walk orders `k : Nat` that a diagonal unit gauge transformation
--     H_{i,j} = uInv(i) * S_{i,j} * u(j)   (modeling S_{ij} * exp(i β (φ_j - φ_i)))
-- with `u(i) * uInv(i) = 1` leaves EVERY diagonal return moment `(H^k)_{p, p}`
-- equal to `(S^k)_{p, p}` (and likewise leaves the order-3 loop `H_{p,q} (H^2)_{q,p}`
-- invariant under all diagonal port gauges).

section PeierlsGaugeInvariance

variable {R : Type} [CommRing R]

local notation "𝟎" => CommRing.zero
local notation "𝟏" => CommRing.one
local infixl:65 " ⊞ " => CommRing.add
local infixl:70 " ⊠ " => CommRing.mul

/-- Diagonal matrix `diag(u)` over `R`. -/
def diagMat {n : Nat} (u : Fin n → R) : Mat n R :=
  fun i j => if i = j then u i else 𝟎

/-- Pure-phase Peierls gradient gauge transform:
    `peierlsGauge u uInv S i j = uInv i * S i j * u j`. -/
def peierlsGauge {n : Nat} (u uInv : Fin n → R) (S : Mat n R) : Mat n R :=
  fun i j => uInv i ⊠ S i j ⊠ u j

theorem diagMat_mul_left {n : Nat} (u : Fin n → R) (A : Mat n R) :
    matMul (diagMat u) A = fun i j => u i ⊠ A i j := by
  funext i j
  simp only [matMul, diagMat]
  have h : finSum n (fun k => (if i = k then u i else 𝟎) ⊠ A k j) =
      finSum n (fun k => if k = i then u i ⊠ A k j else 𝟎) := by
    apply finSum_congr
    intro k
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := fun heq => hki heq.symm
      simp [hik, hki, zero_mul]
  rw [h, finSum_ite_eq i (fun k => u i ⊠ A k j)]

theorem diagMat_mul_right {n : Nat} (A : Mat n R) (u : Fin n → R) :
    matMul A (diagMat u) = fun i j => A i j ⊠ u j := by
  funext i j
  simp only [matMul, diagMat]
  have h : finSum n (fun k => A i k ⊠ (if k = j then u k else 𝟎)) =
      finSum n (fun k => if k = j then A i k ⊠ u k else 𝟎) := by
    apply finSum_congr
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, mul_zero]
  rw [h, finSum_ite_eq j (fun k => A i k ⊠ u k)]

theorem peierlsGauge_eq_conj {n : Nat} (u uInv : Fin n → R) (S : Mat n R) :
    peierlsGauge u uInv S = matMul (matMul (diagMat uInv) S) (diagMat u) := by
  rw [diagMat_mul_left, diagMat_mul_right]
  rfl

theorem diagMat_mul_diagMat {n : Nat} (u v : Fin n → R) :
    matMul (diagMat u) (diagMat v) = diagMat (fun i => u i ⊠ v i) := by
  rw [diagMat_mul_left]
  funext i j
  simp only [diagMat]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, mul_zero]

theorem diagMat_ones_eq_id {n : Nat} (u : Fin n → R) (hu : ∀ i, u i = 𝟏) :
    diagMat u = matId n := by
  funext i j
  simp only [diagMat, matId, hu]

theorem diagMat_mul_inv {n : Nat} (u uInv : Fin n → R) (hinv : ∀ i, u i ⊠ uInv i = 𝟏) :
    matMul (diagMat u) (diagMat uInv) = matId n := by
  rw [diagMat_mul_diagMat]
  exact diagMat_ones_eq_id _ hinv

theorem peierlsGauge_mul {n : Nat} (u uInv : Fin n → R) (hinv : ∀ i, u i ⊠ uInv i = 𝟏)
    (A B : Mat n R) :
    matMul (peierlsGauge u uInv A) (peierlsGauge u uInv B) = peierlsGauge u uInv (matMul A B) := by
  rw [peierlsGauge_eq_conj, peierlsGauge_eq_conj, peierlsGauge_eq_conj]
  rw [matMul_assoc (matMul (diagMat uInv) A) (diagMat u) (matMul (matMul (diagMat uInv) B) (diagMat u))]
  rw [← matMul_assoc (diagMat u) (matMul (diagMat uInv) B) (diagMat u)]
  rw [← matMul_assoc (diagMat u) (diagMat uInv) B]
  rw [diagMat_mul_inv u uInv hinv, matId_mul]
  rw [← matMul_assoc (matMul (diagMat uInv) A) B (diagMat u)]
  rw [matMul_assoc (diagMat uInv) A B]

theorem peierlsGauge_id {n : Nat} (u uInv : Fin n → R) (hinv : ∀ i, u i ⊠ uInv i = 𝟏) :
    peierlsGauge u uInv (matId n) = matId n := by
  funext i j
  simp only [peierlsGauge, matId]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [CommRing.mul_one, CommRing.mul_comm, hinv i]
  · simp only [hij, ite_false, mul_zero, zero_mul]

/-- Exact all-orders matrix power conjugation: `(U_φ† S U_φ)^k = U_φ† S^k U_φ`. -/
theorem peierlsGauge_pow {n : Nat} (u uInv : Fin n → R) (hinv : ∀ i, u i ⊠ uInv i = 𝟏)
    (S : Mat n R) (k : Nat) :
    matPow (peierlsGauge u uInv S) k = peierlsGauge u uInv (matPow S k) := by
  induction k with
  | zero =>
    simp only [matPow]
    exact (peierlsGauge_id u uInv hinv).symm
  | succ k ih =>
    simp only [matPow]
    rw [ih, peierlsGauge_mul u uInv hinv]

/-- **Flagship Theorem 5 (All-Orders Pure-Phase Peierls Gauge Invariance):**
    For ANY commutative ring `R`, ANY dimension `n`, ANY operator `S : Mat n R`, ANY unit
    diagonal phase gauge `u, uInv` (`u i * uInv i = 1`), EVERY port `p : Fin n`, and EVERY
    walk order `k : Nat`, the diagonal return moment of the gauged operator equals that of `S`:
        `((peierlsGauge u uInv S)^k)_{p, p} = (S^k)_{p, p}`. -/
theorem purePhase_peierls_all_orders_gauge_invariant {n : Nat}
    (u uInv : Fin n → R) (hinv : ∀ i, u i ⊠ uInv i = 𝟏)
    (S : Mat n R) (p : Fin n) (k : Nat) :
    matPow (peierlsGauge u uInv S) k p p = matPow S k p p := by
  rw [peierlsGauge_pow u uInv hinv S k]
  simp only [peierlsGauge]
  rw [CommRing.mul_comm (uInv p) (matPow S k p p), CommRing.mul_assoc]
  rw [CommRing.mul_comm (uInv p) (u p), hinv p, CommRing.mul_one]

/-- The order-3 two-port loop product `S_{p,q} * (S^2)_{q,p}` is invariant under every
    diagonal unit gauge transformation `peierlsGauge u uInv S` over any commutative ring `R`. -/
theorem two_port_order3_loop_gauge_invariant {n : Nat}
    (u uInv : Fin n → R) (hinv : ∀ i, u i ⊠ uInv i = 𝟏)
    (S : Mat n R) (p q : Fin n) :
    (peierlsGauge u uInv S p q) ⊠ (matPow (peierlsGauge u uInv S) 2 q p) =
      (S p q) ⊠ (matPow S 2 q p) := by
  rw [peierlsGauge_pow u uInv hinv S 2]
  simp only [peierlsGauge]
  calc
    ((uInv p ⊠ S p q) ⊠ u q) ⊠ ((uInv q ⊠ matPow S 2 q p) ⊠ u p)
        = (((uInv p ⊠ S p q) ⊠ u q) ⊠ (uInv q ⊠ matPow S 2 q p)) ⊠ u p := by
            rw [← CommRing.mul_assoc]
    _   = (((uInv p ⊠ S p q) ⊠ (u q ⊠ uInv q)) ⊠ matPow S 2 q p) ⊠ u p := by
            rw [CommRing.mul_assoc (uInv p ⊠ S p q) (u q) (uInv q ⊠ matPow S 2 q p),
                ← CommRing.mul_assoc (u q) (uInv q) (matPow S 2 q p),
                ← CommRing.mul_assoc (uInv p ⊠ S p q) (u q ⊠ uInv q) (matPow S 2 q p)]
    _   = ((uInv p ⊠ S p q) ⊠ matPow S 2 q p) ⊠ u p := by
            rw [hinv q, CommRing.mul_one]
    _   = (uInv p ⊠ (S p q ⊠ matPow S 2 q p)) ⊠ u p := by
            rw [CommRing.mul_assoc (uInv p) (S p q) (matPow S 2 q p)]
    _   = ((S p q ⊠ matPow S 2 q p) ⊠ uInv p) ⊠ u p := by
            rw [CommRing.mul_comm (uInv p) (S p q ⊠ matPow S 2 q p)]
    _   = (S p q ⊠ matPow S 2 q p) ⊠ (uInv p ⊠ u p) := by
            rw [CommRing.mul_assoc]
    _   = (S p q ⊠ matPow S 2 q p) ⊠ (u p ⊠ uInv p) := by
            rw [CommRing.mul_comm (uInv p) (u p)]
    _   = S p q ⊠ matPow S 2 q p := by
            rw [hinv p, CommRing.mul_one]

end PeierlsGaugeInvariance

/-- Concrete 3x3 ungauged (0-flux) triangle `S_tri` vs chiral `π/2`-flux triangle `chiralTriangleH`:
    Proves that closed-loop flux changes the 3-step return moment (`2 → 0`) even though
    every diagonal phase gauge leaves it invariant (`purePhase_peierls_all_orders_gauge_invariant`). -/
def zeroFluxTriangle : Mat 3 CInt
  | ⟨0, _⟩, ⟨1, _⟩ => CInt.one
  | ⟨1, _⟩, ⟨0, _⟩ => CInt.one
  | ⟨0, _⟩, ⟨2, _⟩ => CInt.one
  | ⟨2, _⟩, ⟨0, _⟩ => CInt.one
  | ⟨1, _⟩, ⟨2, _⟩ => CInt.one
  | ⟨2, _⟩, ⟨1, _⟩ => CInt.one
  | _, _ => CInt.zero

theorem peierls_curl_drops_return_moment_witness :
    matPow zeroFluxTriangle 3 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨2, 0⟩ ∧
    matPow chiralTriangleH 3 ⟨0, by decide⟩ ⟨0, by decide⟩ = ⟨0, 0⟩ ∧
    matPow zeroFluxTriangle 3 ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
    matPow chiralTriangleH 3 ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

-- ============================================================================
-- 9. NON-ABELIAN BLOCK-MATRIX SU(d)/U(d) ALL-ORDERS GAUGE INVARIANCE
-- ============================================================================
-- Upgrades Section 7 from scalar U(1) links to arbitrary d × d non-Abelian
-- block links (covering SU(2), U(2), SU(d), U(d) simultaneously over ANY
-- commutative ring `R`, ANY graph size `n`, ANY fiber dimension `d`, and ALL
-- walk orders `k : Nat`)!

section NonAbelianBlockGauge

variable {R : Type} [CommRing R]

local notation "𝟎" => CommRing.zero
local notation "𝟏" => CommRing.one
local infixl:65 " ⊞ " => CommRing.add
local infixl:70 " ⊠ " => CommRing.mul

/-- Matrix trace `Tr(A) = ∑_{r < d} A r r`. -/
def matTrace {d : Nat} (A : Mat d R) : R :=
  finSum d (fun r => A r r)

/-- Cyclic invariance of matrix trace: `Tr(A * B) = Tr(B * A)`. -/
theorem matTrace_mul_comm {d : Nat} (A B : Mat d R) :
    matTrace (matMul A B) = matTrace (matMul B A) := by
  simp only [matTrace, matMul]
  rw [finSum_comm]
  apply finSum_congr
  intro k
  apply finSum_congr
  intro r
  exact CommRing.mul_comm (A r k) (B k r)

/-- Similarity invariance of matrix trace: if `g * gInv = I_d`, then
    `Tr(gInv * M * g) = Tr(M)`. -/
theorem matTrace_conj {d : Nat} (g gInv M : Mat d R)
    (hinv : matMul g gInv = matId d) :
    matTrace (matMul (matMul gInv M) g) = matTrace M := by
  rw [matTrace_mul_comm (matMul gInv M) g]
  rw [← matMul_assoc g gInv M, hinv, matId_mul]

/-- Zero `d × d` matrix. -/
def matZero (d : Nat) : Mat d R := fun _ _ => 𝟎

theorem matZero_mul {d : Nat} (A : Mat d R) : matMul (matZero d) A = matZero d := by
  funext i j
  simp only [matMul, matZero]
  have h : finSum d (fun k => 𝟎 ⊠ A k j) = finSum d (fun _ => 𝟎) := by
    apply finSum_congr; intro k; exact zero_mul (A k j)
  rw [h, finSum_zero]

theorem matMul_zero {d : Nat} (A : Mat d R) : matMul A (matZero d) = matZero d := by
  funext i j
  simp only [matMul, matZero]
  have h : finSum d (fun k => A i k ⊠ 𝟎) = finSum d (fun _ => 𝟎) := by
    apply finSum_congr; intro k; exact mul_zero (A i k)
  rw [h, finSum_zero]

/-- An `n × n` block matrix whose entries are `d × d` matrices over `R`. -/
abbrev BlkMat (n d : Nat) (R : Type) := Fin n → Fin n → Mat d R

def blkId (n d : Nat) : BlkMat n d R :=
  fun i j => if i = j then matId d else matZero d

/-- Block matrix multiplication `(A * B)_{i, j} = ∑_k A_{i, k} * B_{k, j}`. -/
def blkMul {n d : Nat} (A B : BlkMat n d R) : BlkMat n d R :=
  fun i j r c => finSum n (fun k => matMul (A i k) (B k j) r c)

/-- Block matrix powers `H^k`. -/
def blkPow {n d : Nat} (H : BlkMat n d R) : Nat → BlkMat n d R
  | 0 => blkId n d
  | k + 1 => blkMul H (blkPow H k)

/-- Local non-Abelian gauge transformation `(G⁻¹ H G)_{i, j} = gInv(i) * H_{i, j} * g(j)`. -/
def blkGauge {n d : Nat} (g gInv : Fin n → Mat d R) (H : BlkMat n d R) : BlkMat n d R :=
  fun i j => matMul (matMul (gInv i) (H i j)) (g j)

theorem blkGauge_id {n d : Nat} (g gInv : Fin n → Mat d R)
    (hinvL : ∀ i, matMul (gInv i) (g i) = matId d) :
    blkGauge g gInv (blkId n d) = blkId n d := by
  funext i j r c
  simp only [blkGauge, blkId]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, mul_matId, hinvL i]
  · simp only [hij, ite_false, matMul_zero, matZero_mul]

/-- Left/right matrix multiplication distributes through a `finSum` of `d × d` blocks. -/
theorem matMul_finSum_right {n d : Nat} (L : Mat d R) (F : Fin n → Mat d R) (r c : Fin d) :
    matMul L (fun a b => finSum n (fun k => F k a b)) r c =
    finSum n (fun k => matMul L (F k) r c) := by
  simp only [matMul]
  have h1 : finSum d (fun s => L r s ⊠ finSum n (fun k => F k s c)) =
      finSum d (fun s => finSum n (fun k => L r s ⊠ F k s c)) := by
    apply finSum_congr; intro s; exact finSum_mul_left (L r s) (fun k => F k s c)
  rw [h1, finSum_comm]

theorem matMul_finSum_left {n d : Nat} (F : Fin n → Mat d R) (M : Mat d R) (r c : Fin d) :
    matMul (fun a b => finSum n (fun k => F k a b)) M r c =
    finSum n (fun k => matMul (F k) M r c) := by
  simp only [matMul]
  have h1 : finSum d (fun s => finSum n (fun k => F k r s) ⊠ M s c) =
      finSum d (fun s => finSum n (fun k => F k r s ⊠ M s c)) := by
    apply finSum_congr; intro s; exact finSum_mul_right (fun k => F k r s) (M s c)
  rw [h1, finSum_comm]

theorem blkGauge_mul {n d : Nat} (g gInv : Fin n → Mat d R)
    (hinv : ∀ i, matMul (g i) (gInv i) = matId d) (A B : BlkMat n d R) :
    blkMul (blkGauge g gInv A) (blkGauge g gInv B) = blkGauge g gInv (blkMul A B) := by
  funext i j r c
  simp only [blkMul, blkGauge]
  have hstep : finSum n (fun k =>
      matMul (matMul (matMul (gInv i) (A i k)) (g k)) (matMul (matMul (gInv k) (B k j)) (g j)) r c) =
      finSum n (fun k =>
      matMul (matMul (gInv i) (matMul (A i k) (B k j))) (g j) r c) := by
    apply finSum_congr
    intro k
    have hmat : matMul (matMul (matMul (gInv i) (A i k)) (g k)) (matMul (matMul (gInv k) (B k j)) (g j)) =
        matMul (matMul (gInv i) (matMul (A i k) (B k j))) (g j) := by
      rw [matMul_assoc (matMul (gInv i) (A i k)) (g k)]
      rw [← matMul_assoc (g k) (matMul (gInv k) (B k j)) (g j)]
      rw [← matMul_assoc (g k) (gInv k) (B k j)]
      rw [hinv k, matId_mul]
      rw [← matMul_assoc (matMul (gInv i) (A i k)) (B k j) (g j)]
      rw [matMul_assoc (gInv i) (A i k) (B k j)]
    rw [hmat]
  rw [hstep]
  have hinner : matMul (gInv i) (blkMul A B i j) =
      (fun a b => finSum n (fun k => matMul (gInv i) (matMul (A i k) (B k j)) a b)) := by
    funext a b
    exact matMul_finSum_right (gInv i) (fun k => matMul (A i k) (B k j)) a b
  rw [hinner]
  exact (matMul_finSum_left (fun k => matMul (gInv i) (matMul (A i k) (B k j))) (g j) r c).symm

/-- Exact all-orders non-Abelian block power conjugation: `(G⁻¹ H G)^k = G⁻¹ H^k G`. -/
theorem blkGauge_pow {n d : Nat} (g gInv : Fin n → Mat d R)
    (hinv : ∀ i, matMul (g i) (gInv i) = matId d)
    (hinvL : ∀ i, matMul (gInv i) (g i) = matId d)
    (H : BlkMat n d R) (k : Nat) :
    blkPow (blkGauge g gInv H) k = blkGauge g gInv (blkPow H k) := by
  induction k with
  | zero =>
    simp only [blkPow]
    exact (blkGauge_id g gInv hinvL).symm
  | succ k ih =>
    simp only [blkPow]
    rw [ih, blkGauge_mul g gInv hinv]

/-- **Flagship Theorem 6 (All-Orders Non-Abelian Block-Peierls Gauge Invariance):**
    For EVERY commutative ring `R`, EVERY graph size `n`, EVERY non-Abelian fiber dimension `d`
    (`d = 2` for `SU(2)/U(2)`), EVERY local invertible vertex gauge `g_i`, EVERY port `p`,
    and EVERY walk order `k : Nat`, both the port block trace `Tr(((G⁻¹ H G)^k)_{p,p})` and the
    port block squared trace `Tr((((G⁻¹ H G)^k)_{p,p})^2)` are gauge-invariant. -/
theorem nonabelian_block_peierls_all_orders_gauge_invariant {n d : Nat}
    (g gInv : Fin n → Mat d R)
    (hinv : ∀ i, matMul (g i) (gInv i) = matId d)
    (hinvL : ∀ i, matMul (gInv i) (g i) = matId d)
    (H : BlkMat n d R) (p : Fin n) (k : Nat) :
    matTrace (blkPow (blkGauge g gInv H) k p p) = matTrace (blkPow H k p p) ∧
    matTrace (matMul (blkPow (blkGauge g gInv H) k p p) (blkPow (blkGauge g gInv H) k p p)) =
      matTrace (matMul (blkPow H k p p) (blkPow H k p p)) := by
  rw [blkGauge_pow g gInv hinv hinvL H k]
  simp only [blkGauge]
  constructor
  · exact matTrace_conj (g p) (gInv p) (blkPow H k p p) (hinv p)
  · have hsq : matMul (matMul (matMul (gInv p) (blkPow H k p p)) (g p))
        (matMul (matMul (gInv p) (blkPow H k p p)) (g p)) =
        matMul (matMul (gInv p) (matMul (blkPow H k p p) (blkPow H k p p))) (g p) := by
      rw [matMul_assoc (matMul (gInv p) (blkPow H k p p)) (g p)]
      rw [← matMul_assoc (g p) (matMul (gInv p) (blkPow H k p p)) (g p)]
      rw [← matMul_assoc (g p) (gInv p) (blkPow H k p p)]
      rw [hinv p, matId_mul]
      rw [← matMul_assoc (matMul (gInv p) (blkPow H k p p)) (blkPow H k p p) (g p)]
      rw [matMul_assoc (gInv p) (blkPow H k p p) (blkPow H k p p)]
    rw [hsq]
    exact matTrace_conj (g p) (gInv p) (matMul (blkPow H k p p) (blkPow H k p p)) (hinv p)

end NonAbelianBlockGauge

-- ============================================================================
-- 10. KRAMERS SYMMETRY CANCELLATION ON PURE SU(2) VS U(2) SIGNED FLIP
-- ============================================================================

/-- Quaternion/spinor form `c I + i (x σ_x + y σ_y + z σ_z)` over `CInt`
    (an element of `SU(2)` when normalized by `c^2 + x^2 + y^2 + z^2 = 1`). -/
def su2Elem (c x y z : Int) : Mat 2 CInt
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨c, z⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨y, x⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨-y, x⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨c, -z⟩

/-- Dressed `U(1) × SU(2)` form `(a + i b) * (c I + i (x σ_x + y σ_y + z σ_z))` over `CInt`. -/
def u2Elem (a b c x y z : Int) : Mat 2 CInt :=
  fun i j => CInt.mul ⟨a, b⟩ (su2Elem c x y z i j)

/-- Entrywise complex conjugation `(M̄)_{i,j} = conj(M_{i,j})` over `CInt`
    (matching the action of full matrix transposition `H ↦ Hᵀ = H̄` on a Hermitian block
    Hamiltonian's closed-loop holonomy `Q ↦ Q̄`). -/
def cMatConj {n : Nat} (M : Mat n CInt) : Mat n CInt :=
  fun i j => CInt.conj (M i j)

/-- Exact Hermitian symmetrization `Q + Q†` of a `2 × 2` loop holonomy at a single vector port. -/
def holonomySym (Q : Mat 2 CInt) : Mat 2 CInt :=
  fun i j => CInt.add (Q i j) (cMatAdjoint Q i j)

/-- The three Pauli traces `Tr(σ_x M), Tr(σ_y M), Tr(σ_z M)` of a `2 × 2` matrix over `CInt`. -/
def pauliXTrace (M : Mat 2 CInt) : CInt :=
  CInt.add (M ⟨0, by decide⟩ ⟨1, by decide⟩) (M ⟨1, by decide⟩ ⟨0, by decide⟩)

def pauliYTrace (M : Mat 2 CInt) : CInt :=
  CInt.mul CInt.imUnit (CInt.add (M ⟨0, by decide⟩ ⟨1, by decide⟩) (CInt.neg (M ⟨1, by decide⟩ ⟨0, by decide⟩)))

def pauliZTrace (M : Mat 2 CInt) : CInt :=
  CInt.add (M ⟨0, by decide⟩ ⟨0, by decide⟩) (CInt.neg (M ⟨1, by decide⟩ ⟨1, by decide⟩))

/-- **Flagship Theorem 7 (Pure `SU(2)` Kramers Single-Port Cancellation):**
    For EVERY `Q = c I + i(x σ_x + y σ_y + z σ_z) ∈ SU(2)`, the forward+reverse triangle
    holonomy `Q + Q†` collapses identically to the scalar `2 c I_2`, so ALL THREE Pauli
    traces vanish identically (`Tr(σ_a (Q + Q†)) = 0`). Thus pure `SU(2)` cannot read
    signed handedness from a single vector port! -/
theorem pure_su2_kramers_chirality_cancellation (c x y z : Int) :
    pauliXTrace (holonomySym (su2Elem c x y z)) = CInt.zero ∧
    pauliYTrace (holonomySym (su2Elem c x y z)) = CInt.zero ∧
    pauliZTrace (holonomySym (su2Elem c x y z)) = CInt.zero := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pauliXTrace, holonomySym, cMatAdjoint, su2Elem, CInt.add, CInt.conj, CInt.zero]
    omega
  · simp [pauliYTrace, holonomySym, cMatAdjoint, su2Elem, CInt.add, CInt.neg, CInt.mul, CInt.conj, CInt.imUnit, CInt.zero]
    omega
  · simp [pauliZTrace, holonomySym, cMatAdjoint, su2Elem, CInt.add, CInt.neg, CInt.conj, CInt.zero]
    omega

/-- **Flagship Theorem 8 (`U(2)` Dressing: Abelian Phase Reversal `b ↦ -b`):**
    Dressing the quaternion form `Q` with a `U(1)` phase `(a + i b)` (`b = sin Φ_0 ≠ 0`)
    produces real Pauli traces `-4 b (x, y, z)` in `Q + Q†`, which all flip sign under pure
    Abelian flux reversal `b ↦ -b` at fixed `Q`. (For full matrix transposition `H ↦ Hᵀ = H̄`,
    which maps `Q ↦ Q̄`, see `u2_transpose_flips_pauliY` below.) -/
theorem u2_breaks_kramers_and_flips_sign (a b c x y z : Int) :
    pauliXTrace (holonomySym (u2Elem a b c x y z)) = ⟨-4 * b * x, 0⟩ ∧
    pauliYTrace (holonomySym (u2Elem a b c x y z)) = ⟨-4 * b * y, 0⟩ ∧
    pauliZTrace (holonomySym (u2Elem a b c x y z)) = ⟨-4 * b * z, 0⟩ ∧
    CInt.add (pauliXTrace (holonomySym (u2Elem a b c x y z)))
             (pauliXTrace (holonomySym (u2Elem a (-b) c x y z))) = CInt.zero ∧
    CInt.add (pauliYTrace (holonomySym (u2Elem a b c x y z)))
             (pauliYTrace (holonomySym (u2Elem a (-b) c x y z))) = CInt.zero ∧
    CInt.add (pauliZTrace (holonomySym (u2Elem a b c x y z)))
             (pauliZTrace (holonomySym (u2Elem a (-b) c x y z))) = CInt.zero := by
  have hx : ∀ b' : Int, pauliXTrace (holonomySym (u2Elem a b' c x y z)) = ⟨-4 * b' * x, 0⟩ := by
    intro b'
    simp only [pauliXTrace, holonomySym, cMatAdjoint, u2Elem, su2Elem, CInt.add, CInt.mul, CInt.conj, CInt.mk.injEq]
    constructor <;> grind
  have hy : ∀ b' : Int, pauliYTrace (holonomySym (u2Elem a b' c x y z)) = ⟨-4 * b' * y, 0⟩ := by
    intro b'
    simp only [pauliYTrace, holonomySym, cMatAdjoint, u2Elem, su2Elem, CInt.add, CInt.neg, CInt.mul, CInt.conj, CInt.imUnit, CInt.mk.injEq]
    constructor <;> grind
  have hz : ∀ b' : Int, pauliZTrace (holonomySym (u2Elem a b' c x y z)) = ⟨-4 * b' * z, 0⟩ := by
    intro b'
    simp only [pauliZTrace, holonomySym, cMatAdjoint, u2Elem, su2Elem, CInt.add, CInt.neg, CInt.mul, CInt.conj, CInt.mk.injEq]
    constructor <;> grind
  refine ⟨hx b, hy b, hz b, ?_, ?_, ?_⟩
  · rw [hx b, hx (-b)]; simp only [CInt.add, CInt.zero, CInt.mk.injEq]; constructor <;> grind
  · rw [hy b, hy (-b)]; simp only [CInt.add, CInt.zero, CInt.mk.injEq]; constructor <;> grind
  · rw [hz b, hz (-b)]; simp only [CInt.add, CInt.zero, CInt.mk.injEq]; constructor <;> grind

/-- **Flagship Theorem 8b (`U(2)` Vector Port Under Full Matrix Transposition `H ↦ Hᵀ = H̄`):**
    Under full matrix transposition of a Hermitian block Hamiltonian (`H ↦ Hᵀ = H̄`), a closed
    loop holonomy `Q` maps to its entrywise complex conjugate `Q̄ = cMatConj Q`. Because `σ_y`
    is purely imaginary while `σ_x, σ_z` are real, the Pauli traces of `Q̄ + Q̄†` become
    `(-4 b x, +4 b y, -4 b z)`: the `σ_y` channel flips sign cleanly whenever `b * y ≠ 0`. -/
theorem u2_transpose_flips_pauliY (a b c x y z : Int) :
    pauliXTrace (holonomySym (cMatConj (u2Elem a b c x y z))) = ⟨-4 * b * x, 0⟩ ∧
    pauliYTrace (holonomySym (cMatConj (u2Elem a b c x y z))) = ⟨4 * b * y, 0⟩ ∧
    pauliZTrace (holonomySym (cMatConj (u2Elem a b c x y z))) = ⟨-4 * b * z, 0⟩ ∧
    CInt.add (pauliYTrace (holonomySym (u2Elem a b c x y z)))
             (pauliYTrace (holonomySym (cMatConj (u2Elem a b c x y z)))) = CInt.zero := by
  have hx : pauliXTrace (holonomySym (cMatConj (u2Elem a b c x y z))) = ⟨-4 * b * x, 0⟩ := by
    simp only [pauliXTrace, holonomySym, cMatAdjoint, cMatConj, u2Elem, su2Elem, CInt.add, CInt.mul, CInt.conj, CInt.mk.injEq]
    constructor <;> grind
  have hy_conj : pauliYTrace (holonomySym (cMatConj (u2Elem a b c x y z))) = ⟨4 * b * y, 0⟩ := by
    simp only [pauliYTrace, holonomySym, cMatAdjoint, cMatConj, u2Elem, su2Elem, CInt.add, CInt.neg, CInt.mul, CInt.conj, CInt.imUnit, CInt.mk.injEq]
    constructor <;> grind
  have hy_orig : pauliYTrace (holonomySym (u2Elem a b c x y z)) = ⟨-4 * b * y, 0⟩ := by
    simp only [pauliYTrace, holonomySym, cMatAdjoint, u2Elem, su2Elem, CInt.add, CInt.neg, CInt.mul, CInt.conj, CInt.imUnit, CInt.mk.injEq]
    constructor <;> grind
  have hz : pauliZTrace (holonomySym (cMatConj (u2Elem a b c x y z))) = ⟨-4 * b * z, 0⟩ := by
    simp only [pauliZTrace, holonomySym, cMatAdjoint, cMatConj, u2Elem, su2Elem, CInt.add, CInt.neg, CInt.mul, CInt.conj, CInt.mk.injEq]
    constructor <;> grind
  refine ⟨hx, hy_conj, hz, ?_⟩
  rw [hy_orig, hy_conj]
  simp only [CInt.add, CInt.zero, CInt.mk.injEq]
  constructor <;> grind


-- ============================================================================
-- 11. TWO-OPERATOR SINGLE-PORT SIGNED CHIRAL TWIST OMEGA_PP = [H1, H2*H1]_PP
-- ============================================================================
-- Proves over `CInt` and arbitrary commutative rings `R` that moving from a single
-- operator `H` (which is identically chirality-blind at any single port `p` by
-- Theorem 1!) to a non-commuting Hermitian pair `(H1, H2)`:
--   1. `Ω_pp(H1, H2) = (H1 * H2 * H1 - H2 * H1^2)_{p,p}` is 100% INVARIANT under
--      ALL shared diagonal `U(1)` phase gauge transforms `H_k ↦ U_φ† H_k U_φ`.
--   2. Its imaginary part `Im(Ω_pp)` FLIPS SIGN EXACTLY (`+Φ ↦ -Φ`) under global
--      chirality reversal `(H1, H2) ↦ (H1ᵀ, H2ᵀ)` at a SINGLE scalar port `p`!
--   3. Concrete `3 × 3` Hermitian witness with `Im(Ω_00) = -1 ≠ +1`, formally
--      breaking Theorem 1's single-operator censorship at a single scalar port!

/-- Two-operator commutator `Ω(H1, H2) = H1 H2 H1 - H2 H1²` over any `CommRing R`. -/
def twoOpOmega {R : Type} [CommRing R] {n : Nat} (H1 H2 : Mat n R) : Mat n R :=
  fun i j => CommRing.add (matMul (matMul H1 H2) H1 i j)
                          (CommRing.neg (matMul H2 (matMul H1 H1) i j))

/-- **Flagship Theorem 9 (Shared Diagonal `U(1)` Gauge Invariance of Single-Port `Ω_pp`):**
    Under ANY shared diagonal unit phase gauge `(u, uInv)` (`u i * uInv i = 1`),
    `Ω_pp(U† H1 U, U† H2 U) = Ω_pp(H1, H2)` identically at EVERY single port `p`! -/
theorem two_op_single_port_shared_gauge_invariant {R : Type} [CommRing R] {n : Nat}
    (u uInv : Fin n → R) (hinv : ∀ i, CommRing.mul (u i) (uInv i) = CommRing.one)
    (H1 H2 : Mat n R) (p : Fin n) :
    twoOpOmega (peierlsGauge u uInv H1) (peierlsGauge u uInv H2) p p =
    twoOpOmega H1 H2 p p := by
  simp only [twoOpOmega]
  rw [peierlsGauge_mul u uInv hinv H1 H2]
  rw [peierlsGauge_mul u uInv hinv (matMul H1 H2) H1]
  rw [peierlsGauge_mul u uInv hinv H1 H1]
  rw [peierlsGauge_mul u uInv hinv H2 (matMul H1 H1)]
  simp only [peierlsGauge]
  have hcancel : ∀ x : R, CommRing.mul (CommRing.mul (uInv p) x) (u p) = x := by
    intro x
    rw [CommRing.mul_comm (uInv p) x, CommRing.mul_assoc, CommRing.mul_comm (uInv p) (u p),
        hinv p, CommRing.mul_one]
  rw [hcancel, hcancel]

theorem cint_conj_add (a b : CInt) : CInt.conj (CInt.add a b) = CInt.add (CInt.conj a) (CInt.conj b) := by
  cases a; cases b; simp [CInt.conj, CInt.add]; omega

theorem cint_conj_mul (a b : CInt) : CInt.conj (CInt.mul a b) = CInt.mul (CInt.conj a) (CInt.conj b) := by
  cases a; cases b; simp only [CInt.conj, CInt.mul, CInt.mk.injEq]; constructor <;> grind

theorem cint_finSum_conj {n : Nat} (f : Fin n → CInt) :
    CInt.conj (finSum n f) = finSum n (fun i => CInt.conj (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    change CInt.conj (CInt.add _ _) = CInt.add _ _
    rw [cint_conj_add, ih]

theorem cMatAdjoint_mul {n : Nat} (A B : Mat n CInt) :
    cMatAdjoint (matMul A B) = matMul (cMatAdjoint B) (cMatAdjoint A) := by
  funext i j
  simp only [cMatAdjoint, matMul]
  rw [cint_finSum_conj]
  apply finSum_congr
  intro k
  change CInt.conj (CInt.mul (A j k) (B k i)) = CInt.mul (CInt.conj (B k i)) (CInt.conj (A j k))
  rw [cint_conj_mul]
  exact CommRing.mul_comm (CInt.conj (A j k)) (CInt.conj (B k i))

theorem matTrans_mul_local {R : Type} [CommRing R] {n : Nat} (A B : Mat n R) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  simp only [matTrans, matMul]
  apply finSum_congr
  intro k
  exact CommRing.mul_comm (A j k) (B k i)

/-- **Flagship Theorem 10 (Exact Single-Port Signed Chiral Flip `Im Ω_pp(H1ᵀ, H2ᵀ) = -Im Ω_pp(H1, H2)`):**
    For ANY two Hermitian matrices `H1, H2 : Mat n CInt` (`cMatAdjoint Hk = Hk`) and ANY single
    scalar port `p : Fin n`:
      (a) Reversing bulk chirality `(H1, H2) ↦ (H1ᵀ, H2ᵀ)` EXACTLY NEGATES the imaginary part
          of `[H1, H2 * H1] p p`:
            `(twoOpOmega (matTrans H1) (matTrans H2) p p).im = -(twoOpOmega H1 H2 p p).im`.
      (b) Concrete `3 × 3` Hermitian witness `(chiralTriangleH, witnessH2)` breaks 1-operator
          chirality censorship at port `0` with `Im Ω_00 = -1 ≠ +1`! -/
theorem two_op_single_port_chiral_sign_flip {n : Nat} (H1 H2 : Mat n CInt)
    (h1 : cMatAdjoint H1 = H1) (h2 : cMatAdjoint H2 = H2) (p : Fin n) :
    (twoOpOmega (matTrans H1) (matTrans H2) p p).im = -((twoOpOmega H1 H2 p p).im) := by
  have h_re1 : CInt.conj (matMul (matMul H1 H2) H1 p p) = matMul (matMul H1 H2) H1 p p := by
    have ha : cMatAdjoint (matMul (matMul H1 H2) H1) = matMul (matMul H1 H2) H1 := by
      rw [cMatAdjoint_mul, cMatAdjoint_mul, h1, h2, ← matMul_assoc]
    exact congrFun (congrFun ha p) p
  have h_tr1 : matMul (matMul (matTrans H1) (matTrans H2)) (matTrans H1) p p =
      matMul (matMul H1 H2) H1 p p := by
    rw [← matTrans_mul_local H2 H1, ← matTrans_mul_local H1 (matMul H2 H1), matMul_assoc]
    rfl
  have h_tr2 : matMul (matTrans H2) (matMul (matTrans H1) (matTrans H1)) p p =
      CInt.conj (matMul H2 (matMul H1 H1) p p) := by
    rw [← matTrans_mul_local H1 H1, ← matTrans_mul_local (matMul H1 H1) H2]
    have ha : cMatAdjoint (matMul H2 (matMul H1 H1)) = matMul (matMul H1 H1) H2 := by
      rw [cMatAdjoint_mul, cMatAdjoint_mul, h1, h2]
    exact (congrFun (congrFun ha p) p).symm
  simp only [twoOpOmega]
  rw [h_tr1, h_tr2]
  have him1 : (matMul (matMul H1 H2) H1 p p).im = 0 := by
    have := congrArg CInt.im h_re1
    simp only [CInt.conj] at this
    omega
  change (CInt.add (matMul (matMul H1 H2) H1 p p) (CInt.neg (CInt.conj (matMul H2 (matMul H1 H1) p p)))).im =
      -((CInt.add (matMul (matMul H1 H2) H1 p p) (CInt.neg (matMul H2 (matMul H1 H1) p p))).im)
  simp only [CInt.add, CInt.neg, CInt.conj, him1]
  omega

/-- Concrete `3 × 3` real symmetric second operator `H2` (coupled to `chiralTriangleH` via edge `(0,1)`). -/
def witnessH2 : Mat 3 CInt
  | ⟨0, _⟩, ⟨1, _⟩ => CInt.one
  | ⟨1, _⟩, ⟨0, _⟩ => CInt.one
  | _, _ => CInt.zero

theorem two_op_single_port_chiral_witness :
    cMatAdjoint chiralTriangleH = chiralTriangleH ∧
    cMatAdjoint witnessH2 = witnessH2 ∧
    (twoOpOmega chiralTriangleH witnessH2 ⟨0, by decide⟩ ⟨0, by decide⟩).im = -1 ∧
    (twoOpOmega (matTrans chiralTriangleH) (matTrans witnessH2) ⟨0, by decide⟩ ⟨0, by decide⟩).im = 1 := by
  refine ⟨chiralTriangleH_hermitian, ?_, ?_, ?_⟩
  · funext i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
    | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
  · decide
  · decide


/-- **Flagship Theorem 10b (Exact Zero-Sum Conservation Law of `Ω_pp`):**
    Over ANY commutative ring `R`, for ANY square matrices `H1, H2 : Mat n R`, the sum
    of `Ω_pp(H1, H2) = (H1 H2 H1 - H2 H1²)_{p,p}` over all ports `p : Fin n` vanishes
    identically (`Tr(Ω(H1, H2)) = 0`) by cyclicity of the trace. In particular, for any
    Hermitian pair over `CInt` (or `ℂ`), both `∑_p Re Ω_pp = 0` and `∑_p Im Ω_pp = 0`
    identically, forcing port-wise topographic vectors or RMS/norm pooling. -/
theorem two_op_trace_zero {R : Type} [CommRing R] {n : Nat} (H1 H2 : Mat n R) :
    matTrace (twoOpOmega H1 H2) = CommRing.zero := by
  simp only [matTrace, twoOpOmega]
  rw [finSum_add]
  have hneg : finSum n (fun r => CommRing.neg (matMul H2 (matMul H1 H1) r r)) =
      CommRing.neg (finSum n (fun r => matMul H2 (matMul H1 H1) r r)) := by
    have hsum : CommRing.add (finSum n (fun r => matMul H2 (matMul H1 H1) r r))
        (finSum n (fun r => CommRing.neg (matMul H2 (matMul H1 H1) r r))) =
        CommRing.add (finSum n (fun r => matMul H2 (matMul H1 H1) r r))
        (CommRing.neg (finSum n (fun r => matMul H2 (matMul H1 H1) r r))) := by
      rw [← finSum_add, add_right_neg]
      have hz : finSum n (fun r => CommRing.add (matMul H2 (matMul H1 H1) r r)
          (CommRing.neg (matMul H2 (matMul H1 H1) r r))) = finSum n (fun _ => (CommRing.zero : R)) := by
        apply finSum_congr; intro r; exact add_right_neg _
      rw [hz, finSum_zero]
    exact add_left_cancel hsum
  rw [hneg]
  have hcyc : finSum n (fun r => matMul (matMul H1 H2) H1 r r) =
      finSum n (fun r => matMul H2 (matMul H1 H1) r r) := by
    change matTrace (matMul (matMul H1 H2) H1) = matTrace (matMul H2 (matMul H1 H1))
    rw [matTrace_mul_comm (matMul H1 H2) H1, ← matMul_assoc H1 H1 H2, matTrace_mul_comm (matMul H1 H1) H2]
  rw [hcyc, add_right_neg]

end SinglePortChiralityCensorship

-- ============================================================================
-- STANDARD-AXIOM AUDIT ACROSS ALL FLAGSHIP THEOREMS
-- ============================================================================
#print axioms SinglePortChiralityCensorship.single_port_moment_censorship
#print axioms SinglePortChiralityCensorship.active_1port_control_censored
#print axioms SinglePortChiralityCensorship.entangled_ancilla_1port_censored
#print axioms SinglePortChiralityCensorship.chiral_triangle_2port_breaks_censorship
#print axioms SinglePortChiralityCensorship.chiral_triangle_2port_gauge_inv_loop
#print axioms SinglePortChiralityCensorship.purePhase_peierls_all_orders_gauge_invariant
#print axioms SinglePortChiralityCensorship.two_port_order3_loop_gauge_invariant
#print axioms SinglePortChiralityCensorship.peierls_curl_drops_return_moment_witness
#print axioms SinglePortChiralityCensorship.nonabelian_block_peierls_all_orders_gauge_invariant
#print axioms SinglePortChiralityCensorship.pure_su2_kramers_chirality_cancellation
#print axioms SinglePortChiralityCensorship.u2_breaks_kramers_and_flips_sign
#print axioms SinglePortChiralityCensorship.u2_transpose_flips_pauliY
#print axioms SinglePortChiralityCensorship.two_op_single_port_shared_gauge_invariant
#print axioms SinglePortChiralityCensorship.two_op_single_port_chiral_sign_flip
#print axioms SinglePortChiralityCensorship.two_op_single_port_chiral_witness

#print axioms SinglePortChiralityCensorship.two_op_trace_zero
