/-
  Proof of R. J. Mathar's Recurrence Conjecture for OEIS A351933

  OEIS A351933 (Seiichi Manyama, Feb 26, 2022, https://oeis.org/A351933):
    Expansion of e.g.f. exp(x / (1 - x^2 / 2)), equivalently defined by
      a(0) = 1,
      a(n) = Sum_{k = 0 .. floor((n-1)/2)} ((2k+1)! / 2^k) * C(n-1, 2k) * a(n - 1 - 2k)  (n >= 1).

  Conjecture (R. J. Mathar, Mar 09, 2022):
    For all n >= 4,
      4*a(n) - 4*a(n-1) - 4*(n-1)*(n-2)*a(n-2) - 2*(n-1)*(n-2)*a(n-3)
        + (n-1)*(n-2)*(n-3)*(n-4)*a(n-4) = 0.

  Verified in pure Lean 4 (no Mathlib, no sorry, no native_decide).
-/

namespace A351933Proof

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

private theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change choose n 0 + choose n 1 = n + 1
    rw [choose_zero, ih]
    omega

/-- Closed-form integer value of (2*k + 1)! / 2^k. -/
def coeffK : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 3) * (k + 1) * coeffK k

private theorem coeffK_succ (k : Nat) : coeffK (k + 1) = (2 * k + 3) * (k + 1) * coeffK k := rfl

theorem fact_two_succ (k : Nat) :
    fact (2 * (k + 1) + 1) = (2 * k + 3) * (2 * k + 2) * fact (2 * k + 1) := by
  have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
  have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
  rw [h1, fact_succ, h2, fact_succ, Nat.mul_assoc]

/-- Proves coeffK k = (2*k + 1)! / 2^k exactly (with exact divisibility). -/
theorem coeffK_mul_pow2 (k : Nat) : 2 ^ k * coeffK k = fact (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [fact_two_succ, ← ih, coeffK_succ, Nat.pow_succ]
    have h2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem coeffK_eq_div (k : Nat) : coeffK k = fact (2 * k + 1) / 2 ^ k := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  rw [← coeffK_mul_pow2 k, Nat.mul_div_right _ hpos]

/-- Sum of f 0 + f 1 + ... + f (count - 1). -/
def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_congr {f g : Nat → Nat} (n : Nat) (h : ∀ k, f k = g k) :
    sumRange f n = sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumRange
    rw [ih, h]

/-- Structurally recursive evaluator for OEIS A351933 (reduces directly in kernel). -/
def aFuel : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | fuel + 1, m + 1 =>
    sumRange (fun k => coeffK k * choose m (2 * k) * aFuel fuel (m - 2 * k)) (m / 2 + 1)

/-- Defining sequence of OEIS A351933. -/
def a (n : Nat) : Nat := aFuel n n

private theorem aFuel_eq :
    ∀ (fuel₁ fuel₂ n : Nat), n ≤ fuel₁ → n ≤ fuel₂ → aFuel fuel₁ n = aFuel fuel₂ n
  | fuel₁, fuel₂, 0, _, _ => by cases fuel₁ <;> cases fuel₂ <;> rfl
  | 0, _, _ + 1, h1, _ => by omega
  | _, 0, _ + 1, _, h2 => by omega
  | fuel₁ + 1, fuel₂ + 1, m + 1, h1, h2 => by
    unfold aFuel
    apply sumRange_congr
    intro k
    have hle1 : m - 2 * k ≤ fuel₁ := by omega
    have hle2 : m - 2 * k ≤ fuel₂ := by omega
    rw [aFuel_eq fuel₁ fuel₂ (m - 2 * k) hle1 hle2]

/-- Term T m k = coeffK k * C(m, 2k) * a(m - 2k). -/
def term (m k : Nat) : Nat := coeffK k * choose m (2 * k) * a (m - 2 * k)

/-- Verifies a(n) satisfies the exact defining recurrence of OEIS A351933 for all n = m + 1. -/
theorem a_succ (m : Nat) : a (m + 1) = sumRange (term m) (m / 2 + 1) := by
  change aFuel (m + 1) (m + 1) = _
  unfold aFuel
  apply sumRange_congr
  intro k
  unfold term a
  have h1 : m - 2 * k ≤ m := by omega
  have h2 : m - 2 * k ≤ m - 2 * k := Nat.le_refl _
  rw [aFuel_eq m (m - 2 * k) (m - 2 * k) h1 h2]

-- Verify initial terms match OEIS A351933: 1, 1, 1, 4, 13, 61, 331, 1996
theorem check_a0 : a 0 = 1 := by decide
theorem check_a1 : a 1 = 1 := by decide
theorem check_a2 : a 2 = 1 := by decide
theorem check_a3 : a 3 = 4 := by decide
theorem check_a4 : a 4 = 13 := by decide
theorem check_a5 : a 5 = 61 := by decide
theorem check_a6 : a 6 = 331 := by decide
theorem check_a7 : a 7 = 1996 := by decide

-- Binomial absorption identity: (k + 1) * C(n + 1, k + 1) = (n + 1) * C(n, k)
private theorem succ_mul_choose (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose_one, choose_zero]
      omega
    | succ k =>
      have hch : choose (n + 2) (k + 2) = choose (n + 1) (k + 1) + choose (n + 1) (k + 2) := rfl
      rw [hch, Nat.mul_add]
      have h1 := ih k
      have h2 := ih (k + 1)
      have hsplit : (k + 2) * choose (n + 1) (k + 1) =
          (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        show ((k + 1) + 1) * choose (n + 1) (k + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hrhs : (n + 2) * choose (n + 1) (k + 1) =
          (n + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := by
        show ((n + 1) + 1) * choose (n + 1) (k + 1) = _
        rw [Nat.add_mul, Nat.one_mul]
      have hrec : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      rw [hrhs, hrec, Nat.mul_add]
      omega

/-- Two-step binomial identity: (2k+2)*(2k+1)*C(m+2, 2k+2) = (m+2)*(m+1)*C(m, 2k). -/
private theorem two_step_choose (m k : Nat) :
    (2 * k + 2) * (2 * k + 1) * choose (m + 2) (2 * k + 2) =
      (m + 2) * (m + 1) * choose m (2 * k) := by
  have h1 := succ_mul_choose (m + 1) (2 * k + 1)
  have h2 := succ_mul_choose m (2 * k)
  calc (2 * k + 2) * (2 * k + 1) * choose (m + 2) (2 * k + 2)
      = (2 * k + 1) * ((2 * k + 2) * choose (m + 2) (2 * k + 2)) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
    _ = (2 * k + 1) * ((m + 2) * choose (m + 1) (2 * k + 1)) := by rw [h1]
    _ = (m + 2) * ((2 * k + 1) * choose (m + 1) (2 * k + 1)) := by
        simp only [Nat.mul_left_comm, Nat.mul_comm]
    _ = (m + 2) * ((m + 1) * choose m (2 * k)) := by rw [h2]
    _ = (m + 2) * (m + 1) * choose m (2 * k) := by rw [Nat.mul_assoc]

/-- Exact step relation between term (m + 2) (k + 1) and term m k:
    2 * (2k + 1) * term (m + 2) (k + 1) = (2k + 3) * (m + 2) * (m + 1) * term m k. -/
private theorem term_step (m k : Nat) :
    2 * (2 * k + 1) * term (m + 2) (k + 1) =
      (2 * k + 3) * (m + 2) * (m + 1) * term m k := by
  unfold term
  have hsub : m + 2 - 2 * (k + 1) = m - 2 * k := by omega
  rw [hsub, coeffK_succ]
  have hc := two_step_choose m k
  have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2k]
  calc 2 * (2 * k + 1) * ((2 * k + 3) * (k + 1) * coeffK k * choose (m + 2) (2 * k + 2) * a (m - 2 * k))
      = (2 * k + 3) * coeffK k * ((2 * (k + 1)) * (2 * k + 1) * choose (m + 2) (2 * k + 2)) * a (m - 2 * k) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = (2 * k + 3) * coeffK k * ((2 * k + 2) * (2 * k + 1) * choose (m + 2) (2 * k + 2)) * a (m - 2 * k) := by
        rw [h2k]
    _ = (2 * k + 3) * coeffK k * ((m + 2) * (m + 1) * choose m (2 * k)) * a (m - 2 * k) := by
        rw [hc]
    _ = (2 * k + 3) * (m + 2) * (m + 1) * (coeffK k * choose m (2 * k) * a (m - 2 * k)) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Pointwise cancellation identity for all k >= 0 (shifted by 2):
    4 * term (m + 4) (k + 2) + (m + 4)*(m + 3)*(m + 2)*(m + 1) * term m k
      = 4 * (m + 4)*(m + 3) * term (m + 2) (k + 1). -/
private theorem term_cancel (m k : Nat) :
    4 * term (m + 4) (k + 2) + (m + 4) * (m + 3) * (m + 2) * (m + 1) * term m k =
      4 * (m + 4) * (m + 3) * term (m + 2) (k + 1) := by
  have h1 := term_step (m + 2) (k + 1)
  have hk1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have hm4 : m + 2 + 2 = m + 4 := by omega
  have hm3 : m + 2 + 1 = m + 3 := by omega
  have hk2 : k + 1 + 1 = k + 2 := by omega
  rw [hk1, hm4, hm3, hk2] at h1
  have h2 := term_step m k
  have hpos : 0 < 2 * k + 3 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hlhs : (2 * k + 3) * (4 * term (m + 4) (k + 2) + (m + 4) * (m + 3) * (m + 2) * (m + 1) * term m k) =
      2 * (2 * (2 * k + 3) * term (m + 4) (k + 2)) +
      (m + 4) * (m + 3) * ((2 * k + 3) * (m + 2) * (m + 1) * term m k) := by
    rw [Nat.mul_add]
    congr 1
    · have h4 : (4 : Nat) = 2 * 2 := rfl
      rw [h4]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hlhs, h1, ← h2]
  let X := (m + 4) * (m + 3) * term (m + 2) (k + 1)
  have hA : 2 * ((2 * (k + 1) + 3) * (m + 4) * (m + 3) * term (m + 2) (k + 1)) =
      (4 * k + 10) * X := by
    dsimp [X]
    have hk : 2 * (2 * (k + 1) + 3) = 4 * k + 10 := by omega
    calc 2 * ((2 * (k + 1) + 3) * (m + 4) * (m + 3) * term (m + 2) (k + 1))
        = (2 * (2 * (k + 1) + 3)) * ((m + 4) * (m + 3) * term (m + 2) (k + 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (4 * k + 10) * ((m + 4) * (m + 3) * term (m + 2) (k + 1)) := by rw [hk]
  have hB : (m + 4) * (m + 3) * (2 * (2 * k + 1) * term (m + 2) (k + 1)) =
      (4 * k + 2) * X := by
    dsimp [X]
    have hk : 2 * (2 * k + 1) = 4 * k + 2 := by omega
    calc (m + 4) * (m + 3) * (2 * (2 * k + 1) * term (m + 2) (k + 1))
        = (2 * (2 * k + 1)) * ((m + 4) * (m + 3) * term (m + 2) (k + 1)) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = (4 * k + 2) * ((m + 4) * (m + 3) * term (m + 2) (k + 1)) := by rw [hk]
  have hR : (2 * k + 3) * (4 * (m + 4) * (m + 3) * term (m + 2) (k + 1)) =
      (8 * k + 12) * X := by
    dsimp [X]
    have hk : (2 * k + 3) * 4 = 8 * k + 12 := by omega
    calc (2 * k + 3) * (4 * (m + 4) * (m + 3) * term (m + 2) (k + 1))
        = ((2 * k + 3) * 4) * ((m + 4) * (m + 3) * term (m + 2) (k + 1)) := by
          simp only [Nat.mul_left_comm, Nat.mul_comm]
      _ = (8 * k + 12) * ((m + 4) * (m + 3) * term (m + 2) (k + 1)) := by rw [hk]
  rw [hA, hB, hR, ← Nat.add_mul]
  have hcoef : (4 * k + 10) + (4 * k + 2) = 8 * k + 12 := by omega
  rw [hcoef]

-- Helper lemmas for sumRange
private theorem sumRange_succ_shift (f : Nat → Nat) (n : Nat) :
    sumRange f (n + 1) = f 0 + sumRange (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    unfold sumRange
    rw [ih, Nat.add_assoc]

private theorem sumRange_mul (c : Nat) (f : Nat → Nat) (n : Nat) :
    c * sumRange f n = sumRange (fun k => c * f k) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    unfold sumRange
    rw [Nat.mul_add, ih]

private theorem sumRange_add (f g : Nat → Nat) (n : Nat) :
    sumRange f n + sumRange g n = sumRange (fun k => f k + g k) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    unfold sumRange
    omega

private theorem term_zero (m : Nat) : term m 0 = a m := by
  unfold term coeffK choose
  simp

private theorem term_one (m : Nat) : 2 * term (m + 2) 1 = 3 * (m + 2) * (m + 1) * a m := by
  have h := term_step m 0
  rw [term_zero] at h
  simpa using h

/-- Main recurrence in Nat (for all m >= 0, setting n = m + 4):
    4*a(m+4) + (m+3)*(m+2)*(m+1)*m * a(m) =
      4*a(m+3) + 4*(m+3)*(m+2)*a(m+2) + 2*(m+3)*(m+2)*a(m+1). -/
theorem recurrence_nat (m : Nat) :
    4 * a (m + 4) + (m + 3) * (m + 2) * (m + 1) * m * a m =
      4 * a (m + 3) + 4 * (m + 3) * (m + 2) * a (m + 2) + 2 * (m + 3) * (m + 2) * a (m + 1) := by
  cases m with
  | zero => decide
  | succ r =>
    let L := r / 2 + 1
    have hL1 : (r + 2) / 2 + 1 = L + 1 := by dsimp [L]; omega
    have hL2 : (r + 4) / 2 + 1 = L + 2 := by dsimp [L]; omega
    have ha5 : a (r + 5) = term (r + 4) 0 + term (r + 4) 1 + sumRange (fun k => term (r + 4) (k + 2)) L := by
      rw [a_succ (r + 4), hL2, sumRange_succ_shift, sumRange_succ_shift, Nat.add_assoc]
    have ha3 : a (r + 3) = term (r + 2) 0 + sumRange (fun k => term (r + 2) (k + 1)) L := by
      rw [a_succ (r + 2), hL1, sumRange_succ_shift]
    have ha1 : a (r + 1) = sumRange (term r) L := by
      rw [a_succ r]
    have hsum :
        4 * sumRange (fun k => term (r + 4) (k + 2)) L +
        (r + 4) * (r + 3) * (r + 2) * (r + 1) * sumRange (term r) L =
        4 * (r + 4) * (r + 3) * sumRange (fun k => term (r + 2) (k + 1)) L := by
      rw [sumRange_mul, sumRange_mul, sumRange_mul, sumRange_add]
      exact sumRange_congr L (fun k => term_cancel r k)
    have ht0_4 : term (r + 4) 0 = a (r + 4) := term_zero (r + 4)
    have ht0_2 : term (r + 2) 0 = a (r + 2) := term_zero (r + 2)
    have ht1_4 : 4 * term (r + 4) 1 = 6 * (r + 4) * (r + 3) * a (r + 2) := by
      have h := term_one (r + 2)
      have h4 : r + 2 + 2 = r + 4 := by omega
      have h3 : r + 2 + 1 = r + 3 := by omega
      rw [h4, h3] at h
      calc 4 * term (r + 4) 1
          = 2 * (2 * term (r + 4) 1) := by omega
        _ = 2 * (3 * (r + 4) * (r + 3) * a (r + 2)) := by rw [h]
        _ = (2 * 3) * (r + 4) * (r + 3) * a (r + 2) := by simp only [Nat.mul_assoc]
        _ = 6 * (r + 4) * (r + 3) * a (r + 2) := rfl
    have h6 : 6 * (r + 4) * (r + 3) * a (r + 2) =
        4 * (r + 4) * (r + 3) * a (r + 2) + 2 * (r + 4) * (r + 3) * a (r + 2) := by
      let Y := (r + 4) * (r + 3) * a (r + 2)
      have h6' : 6 * (r + 4) * (r + 3) * a (r + 2) = 6 * Y := by dsimp [Y]; simp only [Nat.mul_assoc]
      have h4' : 4 * (r + 4) * (r + 3) * a (r + 2) = 4 * Y := by dsimp [Y]; simp only [Nat.mul_assoc]
      have h2' : 2 * (r + 4) * (r + 3) * a (r + 2) = 2 * Y := by dsimp [Y]; simp only [Nat.mul_assoc]
      rw [h6', h4', h2']; omega
    have hL : 4 * a (r + 5) =
        4 * a (r + 4) + 6 * (r + 4) * (r + 3) * a (r + 2) +
        4 * sumRange (fun k => term (r + 4) (k + 2)) L := by
      rw [ha5, ht0_4, Nat.mul_add, Nat.mul_add, ht1_4]
    have hR : 4 * (r + 4) * (r + 3) * a (r + 3) =
        4 * (r + 4) * (r + 3) * a (r + 2) +
        4 * (r + 4) * (r + 3) * sumRange (fun k => term (r + 2) (k + 1)) L := by
      rw [ha3, ht0_2, Nat.mul_add]
    have h54 : r + 1 + 4 = r + 5 := by omega
    have h53 : r + 1 + 3 = r + 4 := by omega
    have h52 : r + 1 + 2 = r + 3 := by omega
    have h51 : r + 1 + 1 = r + 2 := by omega
    rw [h54, h53, h52, h51, hL, hR, ha1, h6]
    omega

/-- Exact statement of R. J. Mathar's 2022 recurrence conjecture for OEIS A351933 in Int. -/
theorem a351933_mathar_conjecture (n : Nat) (hn : 4 ≤ n) :
    4 * (a n : Int)
      - 4 * (a (n - 1) : Int)
      - 4 * ((n - 1 : Int) * (n - 2 : Int)) * (a (n - 2) : Int)
      - 2 * ((n - 1 : Int) * (n - 2 : Int)) * (a (n - 3) : Int)
      + ((n - 1 : Int) * (n - 2 : Int) * (n - 3 : Int) * (n - 4 : Int)) * (a (n - 4) : Int) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := recurrence_nat m
  have h1 : m + 4 - 1 = m + 3 := by omega
  have h2 : m + 4 - 2 = m + 2 := by omega
  have h3 : m + 4 - 3 = m + 1 := by omega
  have h4 : m + 4 - 4 = m := by omega
  rw [h1, h2, h3, h4]
  have hint :
      ((4 * a (m + 4) + (m + 3) * (m + 2) * (m + 1) * m * a m : Nat) : Int) =
      ((4 * a (m + 3) + 4 * (m + 3) * (m + 2) * a (m + 2) + 2 * (m + 3) * (m + 2) * a (m + 1) : Nat) : Int) :=
    congrArg Nat.cast h
  repeat rw [Int.natCast_add] at hint
  repeat rw [Int.natCast_mul] at hint
  have h4c : ((4 : Nat) : Int) = 4 := rfl
  have h2c : ((2 : Nat) : Int) = 2 := rfl
  rw [h4c, h2c] at hint
  have c1 : ((m + 4 : Nat) : Int) - 1 = ((m + 3 : Nat) : Int) := by omega
  have c2 : ((m + 4 : Nat) : Int) - 2 = ((m + 2 : Nat) : Int) := by omega
  have c3 : ((m + 4 : Nat) : Int) - 3 = ((m + 1 : Nat) : Int) := by omega
  have c4 : ((m + 4 : Nat) : Int) - 4 = (m : Int) := by omega
  rw [c1, c2, c3, c4]
  have a1 : (4 : Int) * (((m + 3 : Nat) : Int) * ((m + 2 : Nat) : Int)) * (a (m + 2) : Int) =
      4 * ((m + 3 : Nat) : Int) * ((m + 2 : Nat) : Int) * (a (m + 2) : Int) := by
    simp only [Int.mul_assoc]
  have a2 : (2 : Int) * (((m + 3 : Nat) : Int) * ((m + 2 : Nat) : Int)) * (a (m + 1) : Int) =
      2 * ((m + 3 : Nat) : Int) * ((m + 2 : Nat) : Int) * (a (m + 1) : Int) := by
    simp only [Int.mul_assoc]
  rw [a1, a2]
  omega

end A351933Proof

#print axioms A351933Proof.a351933_mathar_conjecture
