
module

import Mathlib

-- TODO figure out what this means
open Classical
open scoped Finset
open Polynomial

noncomputable section

--set_option pp.all true
--set_option pp.notation false -- good for unknown syntax
--set_option pp.numeralTypes true
--set_option pp.funBinderTypes true
--set_option pp.coercions.types true
--set_option pp.explicit true


-- our Crc-sized field
abbrev CrcField (w : Nat) [NeZero w] [Fact (∃ n, w = (2^n)-1)]
    : Type
    := GaloisField 2 w

-- some conveniences
namespace CrcField

    -- CrcField w is instance of Fintype
    instance {w : Nat} [NeZero w] [Fact (∃ n, w = (2^n)-1)]
        : Fintype (CrcField w) := Fintype.ofFinite (GaloisField 2 w)

    -- size of the field
    lemma card (w : Nat) [w_nezero : NeZero w] [Fact (∃ n, w = (2^n)-1)]
        : Nat.card (CrcField w) = 2^w
        := GaloisField.card 2 w w_nezero.out

    -- size of the universe
    lemma card_univ (w : Nat) [NeZero w] [Fact (∃ n, w = (2^n)-1)]
        : #(Finset.univ : Finset (CrcField w)) = Nat.card (CrcField w)
        := by rw [Finset.card_univ, <-Nat.card_eq_fintype_card]

end CrcField

-- w is implicit for rest of file
variable {w : Nat}
    [w_nezero : NeZero w]
    [w_word_sized : Fact (exists e, w = (2^e)-1)]

#check CrcField


-- our permute function
def cube (x : CrcField w) : CrcField w
    := x^3

-- our core gcksum functions
def g (τ : CrcField w -> CrcField w) (x : CrcField w) : CrcField w
    := τ x

def Δδ (τ : CrcField w -> CrcField w) (x Δc : CrcField w) : CrcField w
    := τ (x + Δc) - τ x


-- proof noop is trivial
theorem noop_trivial (g Δc : CrcField w)
    ------------------------
    : Δδ id g Δc = Δc
    ------------------------
    := by
        -- expand delta
        unfold Δδ
        -- simplify
        calc id (g + Δc) - id g
            _ = g + Δc - g  := by apply id_eq
            _ = Δc          := by apply add_sub_cancel_left

-- proof linear is trivial
theorem linear_trivial
        (τ : CrcField w -> CrcField w)
        [τ_linear : Fact (IsLinearMap (CrcField w) τ)]
        (g Δc : CrcField w)
    -------------------------
    : Δδ τ g Δc = τ Δc
    -------------------------
    := by
        -- expand delta
        unfold Δδ
        -- simplify
        calc τ (g + Δc) - τ g
            _ = τ g + τ Δc - τ g := by rw [τ_linear.out.map_add]
            _ = τ Δc             := by ring

-- proof cube is non-trivial
theorem cube_nontrivial (g Δc : CrcField w)
    ----------------------------------------------------
    : Δδ cube g Δc = (g^2)*Δc + g*(Δc^2) + Δc^3
    ----------------------------------------------------
    := by
        -- unfold delta and cube
        unfold Δδ cube
        -- simplify
        calc (g + Δc)^3 - g^3
            _ = (g^2 + 2*g*Δc + Δc^2)*(g + Δc) - g^3
                := by ring
            _ = (g^3 + 2*(g^2)*Δc + g*(Δc^2)
                    + (g^2)*Δc + 2*g*(Δc^2) + Δc^3) - g^3
                := by ring
            _ = (g^2)*Δc + g*(Δc^2) + Δc^3
                    + 2*(g^2)*Δc + 2*g*Δc^2
                := by ring
            _ = (g^2)*Δc + g*(Δc^2) + Δc^3
                := by simp [CharTwo.two_eq_zero]



-- number of solutions to a given function
--
-- note Finset seems generally preferred over Set + Finite:
-- - https://leanprover-community.github.io/mathlib-phrasebook/
--       Additive-combinatorics/Sets/
--       #Mathlib-Phrasebook--Additive-combinatorics--Sets
--
def num_sols (f : CrcField w -> CrcField w) : Nat
    := #{y : CrcField w | ∃ x : CrcField w, f x = y}

-- as an example proof, we know the number of solutions to any τ is
-- limited to the size of our field
lemma num_sols_le_univ (τ' : CrcField w -> CrcField w)
    : num_sols τ' <= 2^w
    := by
        unfold num_sols
        rw [Finset.univ_filter_exists]
        -- image is le univ
        grw [Finset.card_image_le]
        -- which is 2^w
        rw [CrcField.card_univ, CrcField.card]

-- and greater than zero
lemma num_sols_gt_zero (τ' : CrcField w -> CrcField w)
    : 0 < num_sols τ'
    := by
        unfold num_sols
        -- this follows from image preserving nonemptiness
        rw [Finset.card_pos,
            Finset.univ_filter_exists,
            Finset.image_nonempty]
        exact Finset.univ_nonempty



--- proofs! ---


-- proof cube is optimal for delta(x) in GF(2^(2^w)-1)
theorem cube_Δδ_optimal (τ' : CrcField w -> CrcField w) (Δc : CrcField w)
    ----------------------------------------------
    : num_sols (fun x => Δδ cube x Δc)
        >= num_sols (fun x => Δδ τ' x Δc)
    ----------------------------------------------
    := by
        if Δc_zero? : Δc = 0 then
            -- this trivializes when zero
            unfold Δδ
            simp only [Δc_zero?, add_zero, sub_self, ge_iff_le, Std.le_refl]
        else
        -- all functions map x and x - Δc to same, max = 2^w / 2
        --
        -- use 2* to avoid truncation issues
        have τ'_le_half
            : 2*num_sols (fun x => Δδ τ' x Δc) <= 2^w
            := by
                let Δτ' := (fun x => Δδ τ' x Δc)
                -- all Δτ'(x) is 2 -> 1
                have Δτ'_two_to_one
                    : ∀ y ∈ ({y | ∃ x, Δτ' x = y} : Finset (CrcField w)),
                        2 <= #({x | Δτ' x = y} : Finset (CrcField w))
                    := by
                        -- rewrite to there exists an x1
                        intro y
                        simp only [
                            Finset.univ_filter_exists,
                            Finset.mem_image,
                            Finset.mem_univ,
                            true_and,
                            forall_exists_index]
                        intro x1 x1_in_preimage
                        -- subtracting Δc gives us a second solution
                        let x2 := x1 - Δc
                        have x1_ne_x2
                            : x1 ≠ x2
                            := by
                                -- we know this is true because Δc != 0
                                unfold x2
                                rw [ne_eq, Eq.comm, sub_eq_self, <-ne_eq]
                                exact Δc_zero?
                        have x2_in_preimage
                            : Δτ' x2 = y
                            := by calc Δτ' x2
                                _ = τ' (x1 - Δc + Δc) - τ' (x1 - Δc)
                                    := by unfold Δτ' Δδ x2 ; rfl
                                _ = τ' (x1 + Δc) - τ' x1
                                    := by
                                        rw [sub_add_cancel]
                                        simp only [CharTwo.sub_eq_add]
                                        ring
                                _ = Δτ' x1
                                    := by unfold Δτ' Δδ ; rfl
                                _ = y
                                    := by exact x1_in_preimage
                        -- which proves the set is >= 2
                        rw [Nat.succ_le_iff, Finset.one_lt_card]
                        simp only [
                            Finset.mem_filter,
                            Finset.mem_univ,
                            true_and]
                        exact ⟨
                            x1, x1_in_preimage,
                            x2, x2_in_preimage,
                            x1_ne_x2⟩
                -- 2 -> 1 halves the size of our universe
                have Δτ'_halves_univ
                    : 2*#({y | ∃ x, Δτ' x = y} : Finset (CrcField w))
                        <= Nat.card (CrcField w)
                    := by
                        simp only [Finset.univ_filter_exists]
                        -- assume the opposite
                        by_contra Δτ'_gt_univ
                        push Not at Δτ'_gt_univ
                        -- show this via sum of images
                        absurd Finset.card_eq_sum_card_image
                            Δτ' (Finset.univ : Finset (CrcField w))
                        -- if any Δτ' image > 2, sum of images would be
                        -- larger than the universe
                        apply ne_of_lt
                        rw [<-gt_iff_lt]
                        calc ∑ y ∈ Finset.univ.image Δτ', #{x | Δτ' x = y}
                            _ >= ∑ y ∈ Finset.univ.image Δτ', 2
                                := by
                                    apply Finset.sum_le_sum
                                    rw [<-Finset.univ_filter_exists]
                                    apply Δτ'_two_to_one
                            _ = 2*#(Finset.univ.image Δτ')
                                := by
                                    simp only [Finset.sum_const, smul_eq_mul]
                                    ring
                        -- 2*image > univ?
                        rw [CrcField.card_univ]
                        exact Δτ'_gt_univ
                -- simplify things
                calc 2*num_sols (fun x => Δδ τ' x Δc)
                    _ = 2*num_sols Δτ'
                        := by unfold Δτ' ; rfl
                    _ = 2*#{y | ∃ x, Δτ' x = y}
                        := by unfold num_sols ; rfl
                    -- probably smaller than universe
                    _ <= Nat.card (CrcField w)
                        := by apply Δτ'_halves_univ
                    _ = 2^w
                        := by exact CrcField.card w
        -- cube expands to a polynomial of degree 2, min = 2^w / 2
        --
        -- use 2* to avoid truncation issues
        have cube_ge_half
            : 2^w <= 2*num_sols (fun x => Δδ cube x Δc)
            := by
                let Δcube := (fun x => Δδ cube x Δc)
                -- lean knows all sorts of things about polynomials,
                -- we just have to map Δcube to one first
                --
                -- use the polynomial defined in cube_nontrivial
                let Δcube_poly : (CrcField w)[X]
                    := (X^2)*C Δc + X*(C Δc^2) + C Δc^3
                -- prove this is equivalent to cube_nontrivial
                have Δcube_poly_eq
                    : Δcube = Δcube_poly.eval
                    := by
                        ext x
                        unfold Δcube Δcube_poly
                        rw [cube_nontrivial]
                        simp only [
                            X_pow_mul_C,
                            eval_add,
                            eval_mul,
                            eval_C,
                            eval_pow,
                            eval_X,
                            add_left_inj]
                        ring
                -- and we know Δcube_poly is degree 2
                have Δcube_poly_deg2
                    : Δcube_poly.natDegree = 2
                    := by
                        unfold Δcube_poly
                        compute_degree
                        -- the catch is Δc might be zero, but we know
                        -- it's not!
                        . exact Δc_zero?
                        -- also 0 <= 2
                        . norm_num
                        -- and 1 <= 2
                        . norm_num
                -- lean expresses this strangely due to prioritizing
                -- consistent < direction, avoiding truncation, etc,
                -- but our goal here is:
                --
                -- FiniteField.card_image_polynomial_eval
                --     : Fintype.card R
                --         <= p.natDegree
                --             * #(Finset.univ.image
                --                 (fun (x : R) => Polynomial.eval x p))
                --
                suffices
                    Nat.card (CrcField w)
                        <= Δcube_poly.natDegree
                            * #(Finset.univ.image Δcube_poly.eval)
                    by
                        conv => rhs ; calc 2*num_sols (fun x => Δδ cube x Δc)
                            _ = 2*#(Finset.univ.image Δcube)
                                := by simp only [
                                    num_sols,
                                    Δcube,
                                    Finset.univ_filter_exists]
                            _ = 2*#(Finset.univ.image Δcube_poly.eval)
                                := by rw [Δcube_poly_eq]
                            _ = Δcube_poly.natDegree
                                    * #(Finset.univ.image Δcube_poly.eval)
                                := by rw [Δcube_poly_deg2]
                        rw [<-CrcField.card]
                        exact this
                -- can now apply FiniteField.card_image_polynomial_eval
                rw [Nat.card_eq_fintype_card]
                refine FiniteField.card_image_polynomial_eval ?_
                -- just need to show 0 < degree = 2
                rw [<-Polynomial.natDegree_pos_iff_degree_pos,
                    Δcube_poly_deg2]
                norm_num
        -- max = min, we're done here
        linarith



-- proof cube is optimal for g(x) in GF(2^(2^w)-1)
theorem cube_g_optimal (τ' : CrcField w -> CrcField w)
    ----------------------------------------------
    : num_sols (cube : CrcField w -> CrcField w)
        >= num_sols (τ' : CrcField w -> CrcField w)
    ----------------------------------------------
    := by
        -- the basis of our proof
        --
        -- x^e is optimal iff e is coprime with the order of the
        -- field's multiplicative cycle
        --
        -- humorously, we do need the e != 0 condition, because while
        -- τ(x)=x^0 collapses the field to {1}, #{1}=1 turns out to be
        -- coprime with the multiplicative cycle of a 1-bit field!
        -- {0,1}ˣ={1} => #({0,1}ˣ)=1
        --
        have optimal_iff_coprime_mul (e : Nat) [e_nezero : NeZero e]
            : #({y | ∃ x, x^e = y} : Finset (CrcField w))
                    = Nat.card (CrcField w)
                <-> Nat.Coprime e (Nat.card (CrcField w)ˣ)
            := by
                ---- e=0 is funny, everything collapse to {1}, let's that
                ---- out of the way as e_nezero is a useful lemma later
                --if e_zero? : e = 0 then
                --    rw [e_zero?]
                --    -- left side collapse to univ = 1, which it does not
                --    conv => lhs ; lhs ; arg 1 ; calc
                --            ({y | ∃ x, x^0 = y} : Finset (CrcField w))
                --        _ = ({1} : Finset (CrcField w))
                --            := by
                --                ext y
                --                simp only [
                --                    pow_zero,
                --                    exists_const,
                --                    Finset.mem_filter,
                --                    Finset.mem_univ,
                --                    true_and,
                --                    Finset.mem_singleton,
                --                    Eq.comm]
                --                --exact Eq.comm
                --                --simp only [
                --                --    pow_zero,
                --                --    exists_const]
                --                --simp? [
                --                --trace_state
                --                --sorry
                --    rw [Finset.card_singleton]
                --    simp?
                --    --simp only [Eq.comm, Finset.filter_eq']
                --    ----rw [and_iff_left]
                --    ----simp [ne_zero_of_eq_one]
                --    --simp [
                --    --    And.comm,
                --    --    <-Finset.filter_filter,
                --    --    Finset.filter_eq]
                --    ----rw [Finset.mem_singleton]
                --    ----rw [Finset.card_eq_one]
                --    trace_state
                --    sorry
                --else
                -- y=0 is a bit of a special case, but we can eliminate it
                have optimal_eq_nezero_plus_one
                  : #({y | ∃ x, x^e = y} : Finset (CrcField w))
                    = #({y | (∃ x, x^e = y) /\ y ≠ 0} : Finset (CrcField w))
                      + 1
                  := by
                    -- split at y=0 and simplify
                    calc #({y | ∃ x, x^e = y} : Finset (CrcField w))
                      _ = #({y | (∃ x, x^e = y) /\ y ≠ 0}
                            : Finset (CrcField w))
                          + #({y | (∃ x, x^e = y) /\ y = 0}
                            : Finset (CrcField w))
                        := by rw [
                          <-Finset.card_filter_add_card_filter_not (· = 0),
                          Finset.filter_filter,
                          Finset.filter_filter,
                          Nat.add_comm]
                    -- simplifying this gives us a set with
                    -- one element
                    conv => lhs ; rhs ; arg 1 ; calc
                        ({y | (∃ x, x^e = y) /\ y = 0}
                          : Finset (CrcField w))
                      _ = ({0} : Finset (CrcField w))
                        := by
                          -- simplify things
                          ext y
                          simp only [
                            Finset.mem_filter,
                            Finset.mem_univ,
                            true_and,
                            Finset.mem_singleton,
                            and_iff_right_iff_imp]
                          intro y_eqzero
                          -- show 0^3 = 0
                          use 0
                          rw [zero_pow e_nezero.out]
                          exact y_eqzero.symm
                    rw [Finset.card_singleton]
                rw [optimal_eq_nezero_plus_one]
                -- we also want to swap the +1 around, but this is kinda
                -- tricky with Nat truncating to zero, need to show pos
                rw [<-Nat.sub_one_add_one_eq_of_pos Nat.card_pos,
                    Nat.add_right_cancel_iff]
                -- with y=0 eliminated, we can rewrite everything in
                -- terms of our multiplicative cycle
                have optimal_eq_mul
                  : #({y | (∃ x, x^e = y) /\ y ≠ 0} : Finset (CrcField w))
                    = #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ)
                  := by
                    -- we can show this via units equivalence
                    rw [
                      <-Finset.filter_filter,
                      <-Finset.card_subtype (· ≠ 0)]
                    refine Finset.card_equiv unitsEquivNeZero.symm ?_
                    -- now we just need to prove bijectivity
                    intro ⟨y, y_nezero⟩
                    simp only [
                      ne_eq,
                      Finset.univ_filter_exists,
                      Finset.mem_subtype,
                      Finset.mem_image,
                      Finset.mem_univ,
                      true_and,
                      unitsEquivNeZero_symm_apply]
                    simp only [
                      Units.ext_iff,
                      Units.val_pow_eq_pow_val,
                      Units.val_mk0]
                    constructor
                    . -- (∃ x : (CrcField w), x^e = y)
                      --   -> (∃ x : (CrcField w)ˣ, ↑x^e = y)
                      intro ⟨x, τx_eq_y⟩
                      have x_nezero : x ≠ 0
                        := by
                          by_contra x_eqzero
                          absurd τx_eq_y
                          rw [x_eqzero, zero_pow e_nezero.out, Eq.comm]
                          exact y_nezero
                      use Units.mk0 x x_nezero
                      exact τx_eq_y
                    . -- (∃ x : (CrcField w)ˣ, ↑x^e = y)
                      --   -> (∃ x : (CrcField w), x^e = y)
                      intro ⟨x, τx_eq_y⟩
                      use x.val
                rw [optimal_eq_mul, <-Nat.card_units]
                ---- x=0 is a bit of a special case, so let's eliminate it
                ---- while also converting everything into terms of the
                ---- multiplicative cycle
                --have optimal_eq_mul_plus_one
                --  : #({y | ∃ x, x^e = y} : Finset (CrcField w))
                --    = #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ) + 1
                --  := by
                --    -- first let's get rid of that pesky zero case
                --    suffices
                --      #({y | (∃ x, x^e = y) /\ y ≠ 0} : Finset (CrcField w)) + 1
                --        = #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ) + 1
                --      by 
                --        calc #({y | ∃ x, x^e = y} : Finset (CrcField w))
                --          _ = #({y | (∃ x, x^e = y) /\ y ≠ 0}
                --                : Finset (CrcField w))
                --              + #({y | (∃ x, x^e = y) /\ y = 0}
                --                : Finset (CrcField w))
                --            := by rw [
                --                <-Finset.card_filter_add_card_filter_not
                --                  (· = 0),
                --                Finset.filter_filter,
                --                Finset.filter_filter,
                --                Nat.add_comm]
                --        -- simplifying this gives us a set with
                --        -- one element
                --        conv => lhs ; rhs ; arg 1 ; calc
                --            ({y | (∃ x, x^e = y) /\ y = 0}
                --              : Finset (CrcField w))
                --          _ = ({0} : Finset (CrcField w))
                --            := by
                --              -- simplify things
                --              ext y
                --              simp only [
                --                Finset.mem_filter,
                --                Finset.mem_univ,
                --                true_and,
                --                Finset.mem_singleton,
                --                and_iff_right_iff_imp]
                --              intro y_eqzero
                --              -- show 0^3 = 0
                --              use 0
                --              rw [zero_pow e_nezero.out]
                --              exact y_eqzero.symm
                --        rw [Finset.card_singleton]
                --        exact this
                --    -- cancel the +1s
                --    rw [Nat.add_right_cancel_iff]
                --    -- we can show this via units equivalence
                --    rw [
                --      <-Finset.filter_filter,
                --      <-Finset.card_subtype (· ≠ 0)]
                --    refine Finset.card_equiv unitsEquivNeZero.symm ?_
                --    -- now we just need to prove bijectivity
                --    intro ⟨y, y_nezero⟩
                --    simp only [
                --      ne_eq,
                --      Finset.univ_filter_exists,
                --      Finset.mem_subtype,
                --      Finset.mem_image,
                --      Finset.mem_univ,
                --      true_and,
                --      unitsEquivNeZero_symm_apply]
                --    simp only [
                --      Units.ext_iff,
                --      Units.val_pow_eq_pow_val,
                --      Units.val_mk0]
                --    constructor
                --    . -- (∃ x : (CrcField w), x^e = y)
                --      --   -> (∃ x : (CrcField w)ˣ, ↑x^e = y)
                --      intro ⟨x, τx_eq_y⟩
                --      have x_nezero : x ≠ 0
                --        := by
                --          by_contra x_eqzero
                --          absurd τx_eq_y
                --          rw [x_eqzero, zero_pow e_nezero.out, Eq.comm]
                --          exact y_nezero
                --      use Units.mk0 x x_nezero
                --      exact τx_eq_y
                --    . -- (∃ x : (CrcField w)ˣ, ↑x^e = y)
                --      --   -> (∃ x : (CrcField w), x^e = y)
                --      intro ⟨x, τx_eq_y⟩
                --      use x.val
                -- it's useful to show this is equivalent to bijectivity
                have optimal_iff_bijective
                  : #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ)
                      = Nat.card (CrcField w)ˣ
                    <-> Function.Bijective (fun (x : (CrcField w)ˣ) => x^e)
                  := by
                    simp only [
                      Finset.univ_filter_exists,
                      Nat.card_eq_fintype_card]
                    rw [
                      <-Finset.card_univ,
                      Finset.card_image_iff,
                      Finset.coe_univ,
                      Set.injOn_univ]
                    rw [Finite.injective_iff_bijective]
                -- optimal implies coprime
                have coprime_of_optimal
                  : #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ)
                      = Nat.card (CrcField w)ˣ
                    -> Nat.Coprime e (Nat.card (CrcField w)ˣ)
                  := by
                    -- TODO surely this can be simplified
                    -- - exists_prime_orderOf_dvd_card
                    -- - Nat.not_coprime_of_dvd_of_dvd
                    intro e_optimal
                    -- assume the opposite
                    by_contra not_coprime
                    -- not coprime implies gcd not 1
                    have gcd_ne_one := not_coprime 
                    rw [Nat.card_eq_fintype_card,
                        Nat.coprime_iff_gcd_eq_one]
                      at gcd_ne_one
                    -- which means there exists a prime factor
                    obtain ⟨p, p_prime, p_dvd_gcd⟩
                      := Nat.exists_prime_and_dvd gcd_ne_one
                    rw [Nat.dvd_gcd_iff] at p_dvd_gcd
                    obtain ⟨p_dvd_e, p_dvd_mul⟩ := p_dvd_gcd
                    -- implying an element g of order p
                    obtain ⟨g, g_orderof⟩
                      := exists_prime_orderOf_dvd_card p
                        (hp := ⟨p_prime⟩)
                        (hdvd := p_dvd_mul)
                    -- note this implies g != 1
                    have g_ne_one : g ≠ 1
                      := by
                        by_contra g_eq_one
                        absurd g_orderof
                        rw [g_eq_one, orderOf_one, Eq.comm]
                        exact p_prime.ne_one
                    -- p divides e, therefore g^e = 1
                    have g_pow_e_eq_one := p_dvd_e
                    rw [<-g_orderof, orderOf_dvd_iff_pow_eq_one]
                      at g_pow_e_eq_one
                    -- of course, 1^e = 1
                    have one_pow_e_eq_one
                      := one_pow e (M := (CrcField w)ˣ)
                    -- which, if x^e is bijective, implies g = 1
                    have e_bijective := e_optimal
                    rw [optimal_iff_bijective] at e_bijective
                    have g_eq_one : g = 1
                      := by
                        have h := g_pow_e_eq_one
                        rw [<-one_pow_e_eq_one] at h
                        apply e_bijective.1 at h
                        exact h
                    contradiction
                -- coprime implies optimal
                have optimal_of_coprime
                  : Nat.Coprime e (Nat.card (CrcField w)ˣ)
                    -> #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ)
                      = Nat.card (CrcField w)ˣ
                  := by
                    intro e_coprime
                    -- first show cardinality implies x^e bijective
                    rw [optimal_iff_bijective]
                    -- which is only possible if e is coprime
                    refine Nat.Coprime.pow_left_bijective ?_
                    exact e_coprime.symm
                exact ⟨coprime_of_optimal, optimal_of_coprime⟩
        -- unfold things
        unfold num_sols cube
        -- τ'(x) is probably smaller than the universe
        rw [ge_iff_le]
        calc #({y | ∃ x, τ' x = y} : Finset (CrcField w))
            _ <= #(Finset.univ : Finset (CrcField w))
                := by
                    rw [Finset.univ_filter_exists]
                    exact Finset.card_image_le
            _ = Nat.card (CrcField w)
                := by apply CrcField.card_univ
        rw [<-ge_iff_le]
        -- and we can prove equality, which is a stronger case
        apply ge_of_eq
        -- change the goal to coprimality using optimal_iff_coprime_mul
        rw [optimal_iff_coprime_mul 3]
        -- expand order of multiplicative cycle
        obtain ⟨n, n_word_sized⟩ := w_word_sized.out
        conv => rhs ; calc Nat.card (CrcField w)ˣ
            _ = Nat.card (CrcField w) - 1   := by apply Nat.card_units
            _ = 2^w - 1                     := by rw [CrcField.card]
            _ = 2^((2^n)-1) - 1             := by rw [n_word_sized]
        -- note n != 0, otherwise that would imply w = 0
        have n_nezero
            : n ≠ 0
            := by
                by_contra n_eqzero
                absurd n_word_sized
                simp only [n_eqzero, pow_zero, tsub_self]
                exact w_nezero.out
        -- here's the meat of our proof
        --
        -- we can show that 3 is coprime with 2^((2^n)-1) - 1 by
        -- splitting 2^((2^n)-1) - 1 into (2^2^n - 1) - (2^((2^n)-1)),
        -- where 2^2^n - 1 is a product of Fermat numbers, and
        -- 2^((2^n)-1) is a power of two
        --
        have mul_eq_fermat_prod_sub_power_of_two
            -- 01.....1111     = 11.....1111 - 10.....0000
            :  2^((2^n)-1) - 1 = (2^2^n - 1) - (2^((2^n)-1))
            := by calc 2^((2^n)-1) - 1
                _ = (2^((2^n)-1) - 1) + (2^((2^n)-1)) - (2^((2^n)-1))
                    := by rw [add_tsub_cancel_right]
                _ = (2^((2^n)-1) + 2^((2^n)-1) - 1) - (2^((2^n)-1))
                    := by rw [<-Nat.sub_add_comm Nat.one_le_two_pow]
                _ = (2*(2^((2^n)-1)) - 1) - (2^((2^n)-1))
                    := by rw [<-Nat.two_mul]
                _ = (2^((2^n)-1+1) - 1) - (2^((2^n)-1))
                    := by rw [<-pow_succ']
                _ = (2^2^n - 1) - (2^((2^n)-1))
                    := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
        rw [mul_eq_fermat_prod_sub_power_of_two]
        -- 3 divides products of Fermat numbers
        have three_dvd_fermat_prod
            : Dvd.dvd 3 (2^2^n - 1)
            := by
                -- first let's prove 2^2^n - 1 _is_ a product of Fermat
                -- numbers
                have fermat_prod
                    : 2^2^n - 1 = ∏ k ∈ Finset.range n, k.fermatNumber
                    := by
                        calc 2^2^n - 1
                            _ = (2^2^n + 1) - 2
                                := by norm_num
                            _ = n.fermatNumber - 2
                                := by rw [<-Nat.fermatNumber]
                        exact (Nat.prod_fermatNumber n).symm
                rw [fermat_prod]
                -- conveniently, 3 is the smallest Fermat number
                rw [<-Nat.fermatNumber_zero]
                -- which means 3 divides all non-trivial Fermat products
                refine Finset.dvd_prod_of_mem Nat.fermatNumber ?_
                -- just have to show e > 0
                rw [Finset.mem_range,
                    <-Nat.ne_zero_iff_zero_lt]
                exact n_nezero
        -- but 3 does _not_ divide powers of two
        have three_not_dvd_power_of_two
            : ¬Dvd.dvd 3 (2^(2^n-1))
            := by
                -- assume it does
                by_contra three_dvd_power_of_two
                -- only true if 3 divides 2
                have three_dvd_two := three_dvd_power_of_two
                apply Nat.Prime.dvd_of_dvd_pow Nat.prime_three
                    at three_dvd_two
                -- lol
                contradiction
        -- need to also show (2^2^n - 1) > (2^((2^n)-1))
        have fermat_prod_ge_power_of_two
            : (2^2^n - 1) >= (2^((2^n)-1))
            := by
                apply Nat.le_of_lt
                rw [<-Nat.sub_pos_iff_lt,
                    <-mul_eq_fermat_prod_sub_power_of_two]
                simp only [
                    <-n_word_sized,
                    tsub_pos_iff_lt,
                    Nat.one_lt_two_pow_iff]
                exact w_nezero.out
        -- proof that a coprime (b - c) and a divides b implies
        -- a coprime c
        have coprime_dvd_sub_of_coprime (a b c : Nat) (b_ge_c : b >= c)
            : Dvd.dvd a b -> Nat.Coprime a c -> Nat.Coprime a (b - c)
            := by
                intro a_dvd_b a_coprime_c
                -- coprime is equivalent to gcd a b = 1
                unfold Nat.Coprime
                -- Nat.gcd_sub_left_right_of_dvd does most of the work
                -- here, it's basically a proof of the above but in
                -- terms of gcd
                rw [Nat.gcd_sub_left_right_of_dvd a b_ge_c a_dvd_b]
                exact a_coprime_c
        -- now we just need to put everything together
        apply coprime_dvd_sub_of_coprime 3 (2^2^n - 1) (2^((2^n)-1))
        .   exact fermat_prod_ge_power_of_two
        .   -- 3 divides products of Fermat numbers
            exact three_dvd_fermat_prod
        .   -- but 3 does _not_ divide powers of two!
            rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
            exact three_not_dvd_power_of_two



-- QED

