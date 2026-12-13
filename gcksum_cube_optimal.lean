
module
import Mathlib
-- don't bother merging intros
set_option linter.tacticAnalysis.introMerge false

-- some conveniences
infix:50 " /= " => Ne
--notation:50 a:50 " ~ " b:50 => Membership.mem b a
--notation:50 a:50 " /~ " b:50 => not (Membership.mem b a)

-- TODO figure out what this means
open Classical
open scoped Finset
open Polynomial



-- abbrev CrcField
--         (n: Nat) [Fact (exists e, n = 2^((2^e)-1))]
--     : Type
--     := GaloisField 2 n

-- noncomputable def permute
--         {n : Nat} [Fact (exists e, n = 2^((2^e)-1))]
--         (x : CrcField n)
--     : CrcField n
--     := x^3

-- theorem cube_optimal Nat.card { x : ? // x^3    }

-- variable {w : Nat} [Fact (exists e, n = 2^((2^e)-1))]
-- #check GaloisField
-- def CrcField : Type := GaloisField 2 w
-- 


-- TODO replace e with n everywhere, it ends up taking a double meaning
-- (w = (2^e)-1 and τ(x)=x^e which gets confusing)

-- our Crc-sized field
abbrev CrcField (w : Nat) [NeZero w] [Fact (exists e, w = (2^e)-1)]
    : Type
    := GaloisField 2 w

----@[instance_reducible]
----noncomputable
--def FinCrcField (w : Nat) [NeZero w] [Fact (exists e, w = (2^e)-1)]
--    : Type
--    := Fintype (CrcField w)
--    --:= Fintype.ofFinite (CrcField w)

variable {w : Nat}
    [w_nonzero : NeZero w]
    [w_word_sized : Fact (exists e, w = (2^e)-1)]

noncomputable
instance : Fintype (CrcField w) := Fintype.ofFinite (GaloisField 2 w)

--lemma w_nonzero
--    : w /= 0
--    := by
--        #check w_sized.out
--        simp [w_sized.out]
--        trace_state
--        sorry

-- TODO should probably replace this with crcfield_card
-- some useful interim proofs
lemma crcfield_univ
    -- TODO replace this with name assignment everywhere
    : #(@Finset.univ (CrcField w) _) = 2^w
    := by
        -- simplify
        rw [Finset.card_univ]
        -- GaloisField is just scared of 0
        rw [<-Nat.card_eq_fintype_card]
        rw [GaloisField.card _ _ w_nonzero.out]

-- TODO Nat.card or Fintype.card?
lemma crcfield_card
    : Nat.card (CrcField w) = 2^w
    := by
        -- GaloisField is just scared of 0
        --rw [<-Nat.card_eq_fintype_card]
        rw [GaloisField.card _ _ w_nonzero.out]

--lemma crcfield_univ
--    : @Set.univ.ncard (CrcField w) = 2^w
--    := by
--        -- simplify
--        --simp
--        rw [Set.ncard_univ]
--        -- GaloisField is just scared of 0
--        rw [GaloisField.card _ _ w_nonzero.out]

lemma crcfield_finite
    : Finite (CrcField w)
    := inferInstance

--lemma crcfield_nonempty
--    : 0 < #(@Finset.univ (CrcField w) _)
--    := by
--        rw [crcfield_univ]
--        simp

lemma crcfield_nonempty
    : (@Finset.univ (CrcField w) _).Nonempty
    := by
        rw [<-Finset.card_pos, crcfield_univ]
        simp



-- our permute function
noncomputable
def cube (x : CrcField w) : CrcField w
    := x^3

#check CrcField


-- other useful functions
noncomputable
def g (f : CrcField w -> CrcField w) (a : CrcField w) : CrcField w
    := f a

noncomputable
def delta (f : CrcField w -> CrcField w) (a b : CrcField w) : CrcField w
    := f (a + b) - f a


-- proof noop is trivial
theorem noop_trivial (g d_c : CrcField w)
    ------------------------
    : delta id g d_c = d_c
    ------------------------
    := by
        -- expand delta
        unfold delta
        -- simplify
        --calc id (g + d_c) - id g
        --    _ = g + d_c - g         := by apply id_eq
        --    _ = d_c                 := by apply add_sub_cancel_left
        simp

-- proof linear is trivial
theorem linear_trivial
        (f : CrcField w -> CrcField w)
        {f_is_linear : Fact (IsLinearMap (CrcField w) f)}
        (g d_c : CrcField w)
    -------------------------
    : delta f g d_c = f d_c
    -------------------------
    := by
        -- expand delta
        unfold delta
        -- simplify
        calc f (g + d_c) - f g
            _ = f g + f d_c - f g := by rw [f_is_linear.out.map_add]
            _ = f d_c             := by ring

-- proof cube is non-trivial
theorem cube_nontrivial (g d_c : CrcField w)
    ----------------------------------------------------
    : delta cube g d_c = (g^2)*d_c + g*(d_c^2) + d_c^3
    ----------------------------------------------------
    := by
        -- unfold delta
        unfold delta
        -- expand cube
        unfold cube
        ---- prove 3 = 1
        --have h_3_eq_1 : (3 : CrcField w) = (1 : CrcField w)
        --    := by calc (3 : CrcField w)
        --        _ = (1 : CrcField w) + (2 : CrcField w) := by ring
        --        _ = (1 : CrcField w)
        --            := by simp [CharTwo.two_eq_zero]
        ---- simplify
        --calc (g + d_c)^3 - g^3
        --    _ = (g + d_c)*(g + d_c)*(g + d_c) - g^3       := by ring
        --    _ = (g^2 + 2*g*d_c + d_c^2)*(g + d_c) - g^3   := by ring
        --    _ = (g^3 + 2*(g^2)*d_c + g*(d_c^2)
        --        + (g^2)*d_c + 2*g*(d_c^2) + d_c^3) - g^3  := by ring
        --    _ = (g^3 + 3*(g^2)*d_c + 3*g*(d_c^2) + d_c^3)
        --        - g^3                                     := by ring
        --    _ = 3*(g^2)*d_c + 3*g*d_c^2 + d_c^3           := by ring
        --    _ = (g^2)*d_c + g*(d_c^2) + d_c^3
        --        := by simp [h_3_eq_1]
        -- simplify
        calc (g + d_c)^3 - g^3
            _ = (g^2)*d_c + g*(d_c^2) + d_c^3
                    + 2*(g^2)*d_c + 2*g*d_c^2
                := by ring
            _ = (g^2)*d_c + g*(d_c^2) + d_c^3
                := by simp [CharTwo.two_eq_zero]



-- number of solutions to a given function
--
-- note Finset seems generally preferred over Set + Finite:
-- - https://leanprover-community.github.io/mathlib-phrasebook/
--       Additive-combinatorics/Sets/
--       #Mathlib-Phrasebook--Additive-combinatorics--Sets
noncomputable
def sols (f : CrcField w -> CrcField w) : Finset (CrcField w)
    := {y : CrcField w | exists x : CrcField w, f x = y}

noncomputable
def num_sols (f : CrcField w -> CrcField w) : Nat
    := #(sols f)

-- which we know is finite
lemma num_sols_le_univ (f : CrcField w -> CrcField w)
    : num_sols f <= 2^w
    := by
        -- expand num_sols
        unfold num_sols sols
        ---- probably smaller than universe
        --rw [<-crcfield_univ]
        --simp
        --apply Set.ncard_le_card
        -- probably smaller than the universe
        rw [<-crcfield_univ]
        simp
        apply Finset.card_le_univ

-- lemma sols_finite (f : CrcField w -> CrcField w)
--     : Set.Finite (sols f)
--     := Set.toFinite (sols f)

--noncomputable
--def sols_finset (f : CrcField w -> CrcField w) : Finset (CrcField w)
--    -- := Set.Finite.toFinset (sols_finite f) (sols f)
--    := (sols f).toFinset

--lemma num_sols_finset
--        (f : CrcField w -> CrcField w)
--        (g : CrcField w -> CrcField w)
--    : num_sols f
--        = Finset.card {y : Fintype (CrcField w)
--            | exists x : CrcField w, Fintype.ofFinite (g x) = y}
--    := by
--        sorry

--section crcfield_fintype
--noncomputable
--local
--instance : Fintype (CrcField w) := Fintype.ofFinite (GaloisField 2 w)
--
--noncomputable
--def num_sols_finset (f : CrcField w -> CrcField w)
--    : Finset (CrcField w)
--    := Set.toFinset {y : CrcField w | exists x : CrcField w, f x = y}
--end crcfield_fintype
        
        

-- proof cube is optimal for delta(x) in GF(2^(2^w)-1)
theorem cube_delta_optimal
        (d_c : CrcField w)
        --{d_c_nonzero : d_c /= 0}
        (all_f : CrcField w -> CrcField w)
    ----------------------------------------------
    : num_sols (fun x => delta cube x d_c)
        >= num_sols (fun x => delta all_f x d_c)
    ----------------------------------------------
    := by
        -- TODO use if then else?
        by_cases d_c_zero : (d_c = 0)
        -- d_c = 0
        .   -- this trivializes when zero
            unfold delta
            simp [d_c_zero]
        -- d_c /= 0
        .   -- all functions map x and x - d_c to same, max = 2^w / 2
            --
            -- use 2* to avoid truncation issues
            have all_le_half
                : 2*num_sols (fun x => delta all_f x d_c) <= 2^w
                := by
                    let delta_f := (fun x => delta all_f x d_c)
                    --simp
                    -- Finset gives us a few more utilities
                    --rw [Nat.card_eq_card_finite_toFinset num_sols_is_finite]
                    --
                    -- all delta(x) is 2 -> 1
                    have delta_f_2to1
                        : ∀ y ∈ (@Finset.univ (CrcField w) _).image delta_f,
                            2 <= #{x | delta_f x = y}
                        := by
                            -- rewrite to there exists an x1
                            intro y
                            rw [Finset.mem_image]
                            simp
                            intro x1 x1_in_preimage
                            -- subtracting d_c gives us a second solution
                            let x2 := x1 - d_c
                            have x1_ne_x2 : x1 /= x2
                                := by
                                    -- we know this is true because d_c /= 0
                                    -- have h : x1 /= x2 <-> d_c /= 0
                                    --     := by
                                    --         unfold x2
                                    --         simp [Eq.comm]
                                    --have ne_iff_d_c_z : x1 /= x2 <-> d_c_z
                                    --    := by calc x1 /= x2
                                    --        _ <-> not x1
                                    -- exact (calc x1 /= x2
                                    -- _ <-> x1 /= x1 - d_c := by unfold x2 ; rfl)
                                    --_ = d_c /= 0 := by ring
                                    --rw [<-add_eq_left.2 d_c_z]
                                    -- apply Iff.intro
                                    unfold x2
                                    rw [ne_eq, Eq.comm, sub_eq_self, <-ne_eq]
                                    exact d_c_zero
                                    --simp [CharTwo.sub_eq_add]
                                    --simp?
                            have x2_in_preimage : delta_f x2 = y
                                := by calc delta_f x2
                                    _ = all_f (x1 - d_c + d_c)
                                            - all_f (x1 - d_c)
                                        := by unfold delta_f delta x2 ; rfl
                                    _ = all_f (x1 + d_c) - all_f x1
                                        := by
                                            rw [sub_add_cancel]
                                            simp [CharTwo.sub_eq_add]
                                            ring
                                    _ = delta_f x1
                                        := by unfold delta_f delta ; rfl
                                    _ = y
                                        := by exact x1_in_preimage
                            -- which proves the set is >= 2
                            rw [Nat.succ_le_iff, Finset.one_lt_card]
                            -- simp
                            simp only [
                                Finset.mem_filter,
                                Finset.mem_univ,
                                true_and]
                            --have h1 : ∃ x, delta_f x = y := ⟨x1, x1_in_preimage⟩
                            --have h2 : ∃ x, delta_f x = y := ⟨x2, x2_in_preimage⟩
                            --trace_state
                            --exact ⟨h1, h2, x2_ne_x1⟩
                            --exact Exists.mk x1 (And.intro x1_in_preimage (Exists.mk x2 (And.intro x2_in_preimage x2_ne_x1)))
                            exact ⟨
                                x1, x1_in_preimage,
                                x2, x2_in_preimage,
                                x1_ne_x2⟩
                            --rw [Finset.exists_mem_image]
                            --use x1
                            --use x2
                            --constructor
                            --.   exists x1, x1_in_preimage
                            --.   exists x2, x2_in_preimage
                            --.   sorry
                            --apply [Exists.intro]
                            --trace_state
                            --#check Exists.intro x1 x1_in_preimage
                            --exact ⟨Exists.intro x1 x1_in_preimage, Exists.intro x2 x2_in_preimage, x1 /= x2⟩
                            --rw [Finset.forall_mem_image]
                            --simp
                            --intro x1
                            --intro y
                            --rw [Finset.exists_mem_image]
                            --apply Finset.mem_image_of_mem at y_in_image
                            --- Finset.one_lt_card
                            --- Finset.fiber_card_ne_zero_iff_mem_image 
                            --have x1 : delta_f x1 = y
                            --ob ⟨y, hy⟩
                            ---- assume the opposite
                            --by_contra exists'
                            --push Not at exists'
                            --obtain ⟨y, hy⟩ := exists'
                            ----rw [Cardinal.two_le_iff_one_lt]
                            ----rw [<-Nat.lt_iff_add_one_le]
                            --trace_state
                            --rw [Nat.succ_le_iff]
                            --rw [Finset.one_lt_card]
                            ----by_contra gt
                            ----push Not at gt
                            --trace_state
                            --sorry
                    ---- 
                    ----
                    ---- 2 -> 1 halves the size of a set
                    --have delta_f_halves
                    --        (s : Finset (CrcField w))
                    --        (s_nonempty : s.Nonempty)
                    --    : #(s.image delta_f) <= #s/2
                    --    := by
                    --        -- assume the opposite
                    --        by_contra gt
                    --        --have gt : #(s.image delta_f) > #s/2
                    --        --    := by sorry
                    --        -- show this via sum of images
                    --        --calc #(s.image delta_f)
                    --        --    _ = 
                    --        -- rw [Finset.card_eq_sum_card_image delta_f]
                    --        --trace_state
                    --        --sorry
                    --        -- show the size 
                    --        --have sum_image_gt
                    --        --    : s.
                    --        -- show this via sum of images
                    --        --rw at sum_gt [<-Finset.card_eq_sum_card_image
                    --        --    delta_f s]
                    --        -- show this via sum of images
                    --        absurd Finset.card_eq_sum_card_image delta_f s
                    --        --push Not
                    --        --symm
                    --        --have sum_eq
                    --        --    := Finset.card_eq_sum_card_image delta_f s
                    --        --calc at sum_images #{a ~ s | delta_f a = b}
                    --        --    _ >= 2 := delta_f_2_to_1
                    --        -- need a new assumption because > != /=
                    --        have images_gt
                    --            : ∑ b ∈ s.image delta_f,
                    --                #{a ∈ s | delta_f a = b} > #s
                    --            := by
                    --                --calc #{a ∈ s | delta_f a = b}
                    --                --    >= 2 := by apply delta_f_2_to_1
                    --                calc ∑ b ∈ s.image delta_f,
                    --                        #{a ∈ s | delta_f a = b}
                    --                    _ >= ∑ b ∈ s.image delta_f, 2
                    --                        := by 
                    --                            apply Finset.sum_le_sum
                    --                            --exact delta_f_2to1
                    --                            sorry
                    --                            ------apply delta_f_2_to_1
                    --                            ----conv =>
                    --                            ----    lhs
                    --                            ----    rw [delta_f_2_to_1]
                    --                            ----    --apply delta_f_2_to_1
                    --                            ----    trace_state
                    --                            --have h
                    --                            --    : #{a ∈ s | delta_f a = b}
                    --                            --        == 2
                    --                            --    := sorry
                    --                            --rw [h]
                    --                            --sorry
                    --                --trace_state
                    --                sorry
                    --        --calc ∑ b ∈ s.image delta_f,
                    --        --        #{a ∈ s | delta_f a = b}
                    --        --    _ <= ∑ b ∈ s.image delta_f, 2
                    --        --        := by rw [delta_f_2_to_1]
                    --        --    _ = 2*#s
                    --        --        := sorry
                    --        -- whoops, also need s to be nonempty
                    --        --have s_nonzero : 0 < #s := s.card_pos.mpr
                    --        --trace_state
                    --        --apply (mul_ne_zero)
                    --        --simp [lt_two_mul_self sorry]
                    --        --sorry
                    --        omega
                    --
                    -- 2 -> 1 halves the size of our universe
                    have delta_f_halves_univ
                        : 2*#((@Finset.univ (CrcField w) _).image delta_f)
                            <= #(@Finset.univ (CrcField w) _)
                        := by
                            -- assume the opposite
                            by_contra gt
                            push Not at gt
                            -- show this via sum of images
                            absurd
                                Finset.card_eq_sum_card_image
                                    delta_f (@Finset.univ (CrcField w) _)
                            -- need a new assumption because > != /=
                            have images_gt
                                : ∑ b ∈ (@Finset.univ (CrcField w) _).image
                                            delta_f,
                                        #{a | delta_f a = b}
                                    > #(@Finset.univ (CrcField w) _)
                                := by
                                    calc ∑ b ∈ Finset.univ.image delta_f,
                                            #{a | delta_f a = b}
                                        _ >= ∑ b ∈ Finset.univ.image delta_f, 2
                                            := by
                                                apply Finset.sum_le_sum
                                                apply delta_f_2to1
                                        _ = 2*#(Finset.univ.image delta_f)
                                            := by simp; ring
                                    -- 2*image > univ?
                                    exact gt
                            -- simplify, contradiction
                            --omega
                            --rw [gt_iff_lt] at images_ne
                            have images_ne := ne_of_lt images_gt
                            exact images_ne
                    -- simplify things
                    calc 2*num_sols (fun x => delta all_f x d_c)
                        _ = 2*num_sols delta_f
                            := by unfold delta_f ; rfl
                        _ = 2*#(Finset.univ.image delta_f)
                            := by unfold num_sols sols ; simp
                        _ <= #Finset.univ
                            := by apply delta_f_halves_univ
                    -- probably smaller than universe
                    rw [<-crcfield_univ]
                    -- drop the /2
                    --field_simp
                    --calc #Finset.univ / 2 <= (2^w) / 2
                    --    _ <-> #Finset.univ <= 2^w
                    --        := by sorry
                    --    _ <= (2^w) / 2
                    --        := by exact
                    --
                    -- -- expand things
                    -- unfold num_sols sols
                    -- simp
                    -- -- r
                    -- unfold delta_f at delta_f_halves
                    -- rw [delta_f_halves]
                    --
                    -- show this via sum of images
                    --rw [Finset.card_eq_sum_card_image delta_f (sols delta_f)]
                    --rw [<-delta_f_2_to_1]
                    --trace_state
                    -- Finset.card_eq_sum_card_image
                    --sorry
            -- cube expands to a polynomial of degree 2, min = 2^w / 2
            --
            -- use 2* to avoid truncation issues
            have cube_ge_half
                : 2^w <= 2*num_sols (fun x => delta cube x d_c)
                := by
                    let delta_f := (fun x => delta cube x d_c)
                    -- lean knows all sorts of things about polynomials,
                    -- we just have to map delta_f to one first
                    --
                    -- use the polynomial defined in cube_nontrivial
                    let delta_poly : (CrcField w)[X]
                        := (X^2)*C d_c + X*(C d_c^2) + C d_c^3
                    -- prove this is equivalent to cube_nontrivial
                    have delta_poly_eq
                        : delta_f = delta_poly.eval
                        := by
                            ext x
                            unfold delta_f
                            rw [cube_nontrivial]
                            simp [delta_poly]
                            ring
                    -- and we know delta_poly is degree 2
                    have delta_poly_degree2
                        : delta_poly.natDegree = 2
                        := by
                            unfold delta_poly
                            compute_degree
                            -- the catch is d_c might be zero, but we know
                            -- it's not!
                            . exact d_c_zero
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
                    -- simplify things
                    -- TODO could `convert` make this cleaner?
                    conv => rhs ; calc 2*num_sols (fun x => delta cube x d_c)
                        _ = 2*#(Finset.univ.image delta_f)
                            := by simp [delta_f, num_sols, sols]
                        _ = 2*#(Finset.univ.image delta_poly.eval)
                            := by rw [delta_poly_eq]
                        _ = delta_poly.natDegree
                                * #(Finset.univ.image delta_poly.eval)
                            := by rw [delta_poly_degree2]
                    rw [<-crcfield_univ]
                    exact (FiniteField.card_image_polynomial_eval
                        -- 0 < degree = 2
                        (by
                            rw [<-Polynomial.natDegree_pos_iff_degree_pos]
                            simp [delta_poly_degree2]))
            -- max = min, we're done here
            linarith



-- Wow!!! We don't actually need to make this assumption!
--
-- See:
-- - Nat.fermatNumber
-- - Nat.prod_fermatNumber 
-- - Nat.fermatNumber_eq_prod_add_two 
-- - Nat.pow_pow_add_primeFactors_one_lt 
--
---- we now know all Fermat prime factors < 10^19, but I'm not sure this
---- is provable in lean? So going to make an assumption that A023394 is
---- true:
----
---- https://oeis.org/A023394 - Prime factors of Fermat numbers.
---- https://oeis.org/A051179 - a(n) = 2^(2^n) - 1. 
----
--def fermat_prime_factors_le6597069766657 : Finset Nat := {
--    3, 5, 17, 257, 641, 65537, 114689, 274177, 319489, 974849, 2424833,
--    6700417, 13631489, 26017793, 45592577, 63766529, 167772161,
--    825753601, 1214251009, 6487031809, 70525124609, 190274191361,
--    646730219521, 2710954639361, 2748779069441, 4485296422913,
--    6597069766657
--}
--
--axiom fermat_prime_factors_factor_le6597069766657 : 
--
--axiom fermat_prime_factors_prime_le6597069766657 : 



--set_option pp.all true
--set_option pp.notation false -- good for unknown syntax
--set_option pp.numeralTypes true
set_option pp.funBinderTypes true
set_option pp.coercions.types true
--set_option pp.explicit true

--set_option trace.omega true

-- proof cube is optimal for g(x) in GF(2^(2^w)-1)
theorem cube_g_optimal
        (all_f : CrcField w -> CrcField w)
    ----------------------------------------------
    : num_sols (cube : CrcField w -> CrcField w)
        >= num_sols (all_f : CrcField w -> CrcField w)
    ----------------------------------------------
    := by
        -- unfold/simplify things
        unfold num_sols sols cube
        simp
        -- all_f is probably smaller than the universe
        --
        -- also simp moved all_f to the lhs, plz ignore
        calc #(Finset.univ.image all_f)
            _ <= #Finset.univ         := by exact Finset.card_image_le
            _ = Nat.card (CrcField w) := by simp
            --_ =  2^w          := by exact crcfield_univ
        -- we can prove equality, which is a stronger case
        apply le_of_eq
        symm
        -- zero is a special case
        -- TODO does Finset.card_insert_of_notMem make this simpler?
        rw [<-Finset.card_filter_add_card_filter_not (fun y => y = 0)]
        simp only [<-Finset.univ_filter_exists, Finset.filter_filter]
        conv => lhs ; lhs ; calc
                #({y | (∃ x, x^3 = y) /\ y = 0} : Finset (CrcField w))
            _ = #({0} : Finset (CrcField w))
                := by conv => lhs ; arg 1 ; calc
                        ({y | (∃ x, x^3 = y) /\ y = 0} : Finset (CrcField w))
                    _ = ({0} : Finset (CrcField w))
                        := by
                            ext y
                            simp only [
                                Finset.mem_filter,
                                Finset.mem_univ,
                                true_and,
                                Finset.mem_singleton,
                                and_iff_right_iff_imp]
                            intro y_zero
                            -- 0^3 = 0
                            use 0
                            simp only [
                                ne_eq,
                                OfNat.ofNat_ne_zero,
                                not_false_eq_true,
                                zero_pow]
                            symm
                            exact y_zero
            _ = 1 := by apply Finset.card_singleton
        --trace_state
        --rw [<-eq_sub_of_add_eq']
        --apply add_eq_of_eq_sub'
        suffices #({y | (∃ x, x^3 = y) /\ y ≠ 0} : Finset (CrcField w))
                = Nat.card (CrcField w) - 1
            by
                --simp only [<-ne_eq]
                rw [Nat.add_comm]
                refine (Nat.eq_add_of_sub_eq
                    -- kinda tricky with Nat, need to show pos
                    Nat.card_pos
                    ?_).symm
                exact this.symm
                -- TODO adopt this named assignment everywhere
                --have := Nat.card_pos (α := CrcField w)
                --omega
                --trace_state
                --sorry
        --suffices #({y | (∃ x, x^3 = y) /\ y ≠ 0} : Finset (CrcField w))
        --        = Nat.card (CrcField w) - 1
        --    by simp
        --change #{a : CrcField w | (∃ x : CrcField w, x ^ 3 = a) ∧ ¬a = 0} = Nat.card (CrcField w) - 1
        --apply add_eq_of_eq_sub'
        --simp
        --have filter_and
        --    : {y ∈ {y : CrcField w | ∃ x : CrcField w, x^3 = y} | y /= 0}.toFinset
        --        = {y : CrcField w | (∃ x : CrcField w, x^3 = y) /\ y /= 0}
        --    := by sorry
        --rw [filter_and]
        --conv => lhs ; lhs ; arg 1 ; simp [filter_and]
        --rw [Finset.filter_filter]
        --rw [Finset.filter_image]
        --rw [<-Finset.filter_image]
        --rw [<-Finset.univ_filter_exists, Finset.filter_filter, Finset.filter_filter]
        --simp
        --rw [Finset.filter_filter]
        --conv => lhs ; lhs ; arg 1 ; tactic => ext x ; simp
        --rw [Set.toFinset_ofPred]
        --#check
        --rw [Set.sep_ofPred]
        --rw [Set.toFinset_ofPred] --, Finset.filter_filter]
        --rw [Set.mem_sep_iff]
        --rw [Set.toFinset_ofPred]
        --#check
        --rw [Set.sep_ofPred]
        --rw [Set.toFinset_ofPred] --, Finset.filter_filter]
        --rw [Set.mem_sep_iff]
        --conv => lhs ; lhs ; arg 1 ; tactic => ext y ; trace_state ; simp
        --conv =>
        --    lhs
        --    lhs
        --    arg 1
        --    tactic => calc {y ∈ {y | ∃ x, x ^ 3 = y} | y /= 0}
        --        _ = {y | ∃ x, x ^ 3 = y /\ y /= 0} 
        --            := by sorry -- simp [Finest.filter_filter]
        --have filter_image_eq_image (h : Prop) (h' : Prop)
        --    : {z ∈ {y : CrcField w | h} | h'}
        --        = {z : CrcField w | h /\ h'}
        --    := by sorry
        --rw [filter_image_eq_image]
        -- zero is a special case
        --calc #{y : CrcField w | ∃ x : CrcField w, x^3 = y}
        --    _ = #{y : CrcField w | ∃ x : CrcField w, x^3 = y /\ y ≠ 0}
        --            + #{y : CrcField w | ∃ x : CrcField w, x^3 = y /\ y = 0}
        --        := by
        --            conv => lhs ; arg 1 ; tactic => 
        --                ext y
        --                simp
        --conv => lhs ; ext y
        --simp [Finset.filter_filter]
        --rw [Finset.mem_filter]
        --rw [<-Finset.filter_image]
        --trace_state
        --conv => lhs ; rhs ; arg 1 ; calc {a ∈ {y : CrcField w | ∃ x, x^3 = y} | ¬a = 0}
        --    _ = {y : CrcField w | ∃ x, x^3 = y /\ ¬y = 0}
        --        := by ext` y ; simp
        --trace_state
        --by_cases y_zero : y == 0
        --.   sorry
        --trace_state
        -- x^e is optimal iff e is coprime with the order of the
        -- field's multiplicative cycle
        have optimal_iff_coprime_mul (e : Nat) -- [e_nezero : NeZero e]
            : #({y | (∃ x, x^e = y) /\ y ≠ 0} : Finset (CrcField w))
                    = Nat.card (CrcField w) - 1
                <-> Nat.Coprime e (Nat.card (CrcField w)ˣ)
            := by
                -- - unitsEquivNeZero
                --
                -- first lets get everything into the same type
                have card_optimal_eq_mul
                    : #({y | (∃ x, x^e = y) /\ y ≠ 0} : Finset (CrcField w))
                        = #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ)
                    := by
                        if e_zero : e = 0 then
                            simp [e_zero]
                            --rw [and_iff_left]
                            --simp [ne_zero_of_eq_one]
                            simp [
                                And.comm,
                                <-Finset.filter_filter,
                                Finset.filter_eq]
                            --rw [Finset.mem_singleton]
                            --rw [Finset.card_eq_one]
                            --trace_state
                            --sorry
                        else
                        -- show via units equivalence
                        rw [<-Finset.filter_filter,
                            -- TODO adopt this anon fun syntax everywhere?
                            <-Finset.card_subtype (· ≠ 0)]
                        refine (Finset.card_equiv unitsEquivNeZero.symm ?_)
                        -- now we just need to prove bijectivity
                        intro ⟨y, y_nezero⟩
                        simp --[y_nezero]
                        --constructor
                        --.   intro ⟨x, x_f⟩
                        --    use x
                        --    trace_state
                        --    sorry
                        --.  sorry
                        simp only [
                            Units.ext_iff,
                            Units.val_pow_eq_pow_val,
                            Units.val_mk0]
                        --refine (Equiv.exists_congr ?_ ?_)
                        constructor
                        .   intro ⟨x, x_f⟩
                            have x_nezero : x ≠ 0
                                := by
                                    --rw [ne_eq, y_nezero] at x_f
                                    by_contra x_eqzero
                                    absurd x_f
                                    rw [x_eqzero,
                                        zero_pow e_zero,
                                        Eq.comm]
                                    exact y_nezero
                            use (Units.mk0 x x_nezero)
                            exact x_f
                        .   intro ⟨x, x_f⟩
                            use x.val
                        --congr 1
                        --ext x
                        --simp? [unitsEquivNeZero, Units.ext_iff]
                        --rw [Finset.filter_and]
                        --rw [Finset.univ_filter_exists]
                        --rw [<-Finset.mem_filter (p := (· ≠ 0))]
                        --rw [<-Finset.coe_filter_univ]
                        --rw [<-Finset.coe_filter]
                        ---- show via an equivalence relationship
                        --refine (Finset.card_equiv ?_ ?_)
                        --. trace_state ; sorry
                        --. trace_state ; sorry
                        ---- prove via bijection
                        --refine (Finset.card_bij ?_ ?_ ?_ ?_)
                        ---- first show a mapping from a -> b
                        --. trace_state ; sorry
                        --. trace_state ; sorry
                        --. trace_state ; sorry
                        --. trace_state ; sorry
                        --symm
                        --calc #({y | ∃ x, x^e = y} : Finset (CrcField w)ˣ)
                        --    _ = #({y | ∃ x, x^e = y}
                        --            : Finset {y : (CrcField w) // y ≠ 0})
                        --        := by
                        ----have
                        ----    : #({y | (∃ x, x^e = y) /\ y ≠ 0}
                        ----            : Finset (CrcField w))
                        ----        = #({y | ∃ x : (CrcField w), x^e = y}
                        ----            : Finset {y : (CrcField w) // y ≠ 0})
                        ----    := by sorry
                        ------rw [Finset.card_equiv this]
                        ----rw [this]
                        ----simp?
                        ----rw [unitsEquivNeZero.symm]
                        ----refine (Finset.card_equiv ?_ ?_)
                        ----.   trace_state
                        ----    sorry
                        ----. sorry
                        ----ext y
                        ----simp?
                        --trace_state
                        --sorry
                rw [card_optimal_eq_mul, <-Nat.card_units]
                -- it's useful to show this is equivalent to bijectivity
                have optimal_iff_bijective
                    : #({y | (∃ x, x^e = y)} : Finset (CrcField w)ˣ)
                            = Nat.card (CrcField w)ˣ
                        <-> Function.Bijective (fun (x : (CrcField w)ˣ) => x^e)
                    := by
                        simp only [
                            Finset.univ_filter_exists,
                            Nat.card_eq_fintype_card]
                        rw [<-Finset.card_univ,
                            Finset.card_image_iff,
                            Finset.coe_univ,
                            Set.injOn_univ]
                        rw [Finite.injective_iff_bijective]
                --rw [Finset.card_equiv this]
                --simp?
                have coprime_of_optimal
                    : #({y | (∃ x, x^e = y)} : Finset (CrcField w)ˣ)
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
                            Nat.coprime_iff_gcd_eq_one] at gcd_ne_one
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
                                --have h := p_prime
                                --rw [ne_eq, <-orderOf_one]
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
                        --orderOf_dvd_iff_pow_eq_one
                        --simp? at p_dvd_gcd
                        --absurd e_optimal
                        --trace_state
                        --sorry
                        contradiction
                -- coprime implies optimal
                have optimal_of_coprime
                    : Nat.Coprime e (Nat.card (CrcField w)ˣ)
                        -> #({y | (∃ x, x^e = y)} : Finset (CrcField w)ˣ)
                            = Nat.card (CrcField w)ˣ
                    := by
                        intro e_coprime
                        --first show cardinality implies x^e bijective
                        rw [optimal_iff_bijective]
                        --simp? [
                        --    Finset.univ_filter_exists,
                        --    Nat.card_eq_fintype_card]
                        --rw [<-Finset.card_univ,
                        --    Finset.card_image_iff,
                        --    Finset.coe_univ,
                        --    Set.injOn_univ]
                        --rw [Finite.injective_iff_bijective]
                        -- which is only possible if e is coprime
                        refine (Nat.Coprime.pow_left_bijective ?_)
                        --rw [Nat.card_eq_fintype_card]
                        exact e_coprime.symm
                exact ⟨coprime_of_optimal, optimal_of_coprime⟩
                --trace_state
                --sorry
        --have optimal_iff_coprime_mul' (e : Nat)
        --    : #({y | ∃ x, x^e = y /\ y ≠ 0} : Finset (CrcField w))
        --            = Nat.card (CrcField w) - 1
        --        <-> Nat.Coprime e (Fintype.card (CrcField w)ˣ)
        --    := by
        --        conv => lhs ; lhs ; arg 1 ; calc
        --                ({y | ∃ x, x^e = y /\ y ≠ 0} : Finset (CrcField w))
        --            _ = (Finset.univ : Finset (CrcField w)ˣ)
        --                := by
        --                    ext y
        --                    simp only [
        --                        ne_eq,
        --                        exists_and_right,
        --                        Finset.mem_filter,
        --                        Finset.mem_univ,
        --                        true_and,
        --                        Finset.pure_def,
        --                        Finset.bind_def,
        --                        Finset.sup_singleton_apply,
        --                        Finset.mem_image]
        --                    trace_state
        --                    sorry
        --        ----calc #{y : CrcField w | ∃ x : CrcField w, x^e = y}
        --        ----    = Nat.card (CrcField w)
        --        ---- - Mathlib.GroupTheory.OrderOfElement
        --        ---- - Nat.Coprime.orderOf_pow
        --        ---- - IsCyclic.exists_generator
        --        ---- - Fintype.card_units.
        --        ---- - Subgroup.mem_zpowers_iff
        --        ---- _ <-> #{y : CrcField w | ∃ x : CrcField w, zpowers x = y} := by trace_state ; sorry
        --        ---- zero is a special case
        --        ----_ <-> Nat.Coprime e (Fintype.card (CrcField w)ˣ)
        --        ----    := by sorry
        --        ----by_cases d_c_zero : (d_c = 0)
        --        ----
        --        ---- - Nat.Coprime.orderOf_pow
        --        ---- - Subgroup.mem_zpowers_iff
        --        ---- - IsCyclic.exists_generator
        --        ---- -- Subgroup.zpowers
        --        ---- -- Fintype.card_zpowers
        --        ---- -- orderOf_dvd_card
        --        ---- -- image_range_orderOf 
        --        ---- --- Nat.Coprime.pow_left_bijective
        --        ---- --- Finset.card_image_iff
        --        ---- --- Finset.card_image_of_injective
        --        ---- --- Fintype.bijective_iff_injective_and_card
        --        ---- --- Nat.bijective_iff_injective_and_card
        --        ----
        --        ------ zpowers is the set of power of an element
        --        ----conv => lhs ; lhs ; arg 1 ; calc
        --        ----        ({y | (∃ x, x^3 = y) /\ y ≠ 0} : Finset (CrcField w))
        --        ----    _ = ({y | y ∈ zpowers /\ y ≠ 0} : Finset (CrcField w))
        --        ----rw [<-Subgroup.mem_zpowers_iff]
        --        ---- this is equivalent to stating f(x) = x^e is bijective
        --        --simp [Finset.univ_filter_exists, Nat.card_eq_fintype_card]
        --        ----rw [Nat.card_eq_finsetCard]
        --        ----rw [Finset.card_image_iff (α := CrcField w) (β := CrcField w)]
        --        ---- injective
        --        --rw [<-Finset.card_univ,
        --        --    Finset.card_image_iff,
        --        --    Finset.coe_univ,
        --        --    Set.injOn_univ]
        --        ----rw [<-Finset.card_univ]
        --        ----rw [<-(Finset.card_image_of_injective (Finset.univ (α := CrcField w)) _ (α := CrcField w) (β := CrcField w))]
        --        ----rw [<-Finset.card_image_of_injective (Finset.univ (α := CrcField w)) (α := CrcField w) (β := CrcField w) (f := fun x => x^e)]
        --        ---- surjective
        --        --rw [Finite.injective_iff_bijective]
        --        --rw [Nat.coprime_comm]
        --        --rw [<-Nat.card_eq_fintype_card]
        --        --refine ⟨?_, Nat.Coprime.pow_left_bijective⟩
        --        ----rw [Function.Injective.bijective_of_finite]
        --        ----rw [<-and_iff_right (Fintype.card_congr' _)]
        --        ----(Fintype.card (CrcField w) = Fintype.card (CrcField w))]
        --        ----rw [<-Fintype.bijective_iff_injective_and_card]
        --        ----have h := Nat.Coprime.pow_left_bijective (n := 3) (G := (CrcField w)ˣ)
        --        ----rw [<-h]
        --        --trace_state
        --        sorry
        -- change the goal to coprimality using optimal_iff_coprime_mul
        apply (optimal_iff_coprime_mul 3).mpr
        -- expand order of multiplicative cycle
        obtain ⟨e, w_word_sized'⟩ := w_word_sized.out
        conv => rhs ; calc Nat.card (CrcField w)ˣ
            _ = Nat.card (CrcField w) - 1     := by apply Nat.card_units
            _ = 2^w - 1                       := by rw [crcfield_card]
            _ = 2^((2^e)-1) - 1               := by rw [w_word_sized']
        -- note e != 0, otherwise that implies w = 0
        have e_nezero
            : e ≠ 0
            := by
                by_contra e_eqzero
                absurd w_word_sized'
                simp only [e_eqzero, pow_zero, tsub_self]
                -- TODO use consistent names for these...
                exact w_nonzero.out
        -- here's the meat of our proof, 3 is coprime with
        -- 2^((2^e)-1) - 1
        --
        -- which expands to (2^2^e - 1) - (2^((2^e)-1)), where 2^2^e - 1
        -- is a product of Fermat numbers, and 2^((2^e)-1) is a power of
        -- two
        have eq_22e11_22e1_sub_22e1
            -- 01.....1111     = 11.....1111 - 10.....0000
            :  2^((2^e)-1) - 1 = (2^2^e - 1) - (2^((2^e)-1))
            := by calc 2^((2^e)-1) - 1
                _ = (2^((2^e)-1) - 1) + (2^((2^e)-1)) - (2^((2^e)-1))
                    := by rw [add_tsub_cancel_right]
                _ = (2^((2^e)-1) + 2^((2^e)-1) - 1) - (2^((2^e)-1))
                    := by rw [<-Nat.sub_add_comm Nat.one_le_two_pow]
                _ = (2*(2^((2^e)-1)) - 1) - (2^((2^e)-1))
                    := by rw [<-Nat.two_mul]
                _ = (2^((2^e)-1+1) - 1) - (2^((2^e)-1))
                    := by rw [<-pow_succ']
                _ = (2^2^e - 1) - (2^((2^e)-1))
                    := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
        --conv => rhs ; calc 2^((2^e)-1) - 1
        --    _ = (2^((2^e)-1) - 1) + (2^((2^e)-1)) - (2^((2^e)-1))
        --        := by rw [add_tsub_cancel_right]
        --    _ = (2^((2^e)-1) + 2^((2^e)-1) - 1) - (2^((2^e)-1))
        --        := by rw [<-Nat.sub_add_comm Nat.one_le_two_pow]
        --    _ = (2*(2^((2^e)-1)) - 1) - (2^((2^e)-1))
        --        := by rw [<-Nat.two_mul]
        --    _ = (2^((2^e)-1+1) - 1) - (2^((2^e)-1))
        --        := by rw [<-pow_succ']
        --    _ = (2^2^e - 1) - (2^((2^e)-1))
        --        := by rw [Nat.sub_add_cancel Nat.one_le_two_pow]
        rw [eq_22e11_22e1_sub_22e1]
        -- 3 divides products of Fermat numbers
        have three_dvd_fermat_prod
            : Dvd.dvd 3 (2^2^e - 1)
            := by
                -- first let's prove 2^2^e - 1 _is_ a product of Fermat
                -- numbers
                have fermat_prod
                    : 2^2^e - 1 = ∏ k ∈ Finset.range e, k.fermatNumber
                    := by
                        calc 2^2^e - 1
                            _ = (2^2^e + 1) - 2
                                := by simp
                            _ = e.fermatNumber - 2
                                := by rw [<-Nat.fermatNumber]
                        symm
                        apply Nat.prod_fermatNumber
                rw [fermat_prod]
                ---- this implies 3 only divides 2^2^e - 1 if it divides
                ---- some Fermat number in the product
                --have exists_dvd_fermat_prod
                --    : ∃ k ∈ Finset.range e,
                --        Dvd.dvd
                --            k.fermatNumber
                --            (∏ k ∈ Finset.range e, k.fermatNumber)
                --    := by
                --        have e_nonempty
                --            : (Finset.range e).Nonempty
                --            := by
                --                rw [Finset.nonempty_range_iff]
                --                exact e_nezero
                --        obtain ⟨k, k_in_e⟩ := e_nonempty
                --        use k
                --        simp only [k_in_e, true_and]
                --        --    Finset.dvd_prod_of_mem
                --        --        Nat.fermatNumber
                --        --        k_in_e⟩⟩
                --        --intro ⟨d, d_in_e⟩
                --        exact (Finset.dvd_prod_of_mem
                --            Nat.fermatNumber
                --            k_in_e)
                --        --trace_state
                --        --sorry
                --obtain ⟨k, k_in_e, k_dvd_fermat_prod⟩
                --    := exists_dvd_fermat_prod
                --refine (dvd_trans ?_ k_dvd_fermat_prod)
                ----refine (Finset.dvd_prod_of_mem ?_ ?_)
                -- 3 is conveniently the smallest Fermat number
                rw [<-Nat.fermatNumber_zero]
                -- which means 3 divides all non-trivial Fermat products
                refine (Finset.dvd_prod_of_mem Nat.fermatNumber ?_)
                -- just have to show e > 0
                rw [Finset.mem_range]
                rw [<-Nat.ne_zero_iff_zero_lt]
                exact e_nezero
                -- apply Nat.pow_pow_add_primeFactors_one_lt 
        -- but 3 does _not_ divide powers of two
        have three_not_dvd_power_of_two
            : ¬(Dvd.dvd 3 (2^(2^e-1)))
            := by
                -- assume it does
                by_contra three_dvd_power_of_two
                -- only true if 3 divides 2
                have three_dvd_two := three_dvd_power_of_two
                apply (Nat.Prime.dvd_of_dvd_pow Nat.prime_three)
                    at three_dvd_two
                -- lol
                contradiction
                --trace_state
                --sorry
        -- not generally true, but true with e!
        have fermat_prod_ge_power_of_two
            : (2^2^e - 1) >= (2^((2^e)-1))
            := by
                ----rw [ge_iff_le, <-sub_nonneg]
                ---- sub_nonneg
                --have h : 2^e >= 1 := Nat.one_le_two_pow
                --trace_state
                ---- note this uses mul_eq_22e1_sub_22e1 in its proof
                --omega
                --rw [ge_iff_le]
                apply Nat.le_of_lt
                rw [<-Nat.sub_pos_iff_lt]
                rw [<-eq_22e11_22e1_sub_22e1]
                simp [<-w_word_sized', w_nonzero.out]
                --apply w_nonzero.out
                --trace_state
                --sorry
        --apply Nat.Coprime.symm
        unfold Nat.Coprime
        rw [Nat.gcd_comm,
            Nat.gcd_sub_left_left_of_dvd 3
                fermat_prod_ge_power_of_two
                three_dvd_fermat_prod,
            Nat.gcd_comm]
        --exact three_not_dvd_power_of_two
        --change Nat.Coprime 3 (2^(2^e-1))
        rw [<-Nat.coprime_iff_gcd_eq_one,
            Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
        exact three_not_dvd_power_of_two
        --apply Nat.Coprime.coprime_dvd_left three_dvd_prod_fermat
        --apply (Nat.coprime_self_sub_right sorry).mpr
        --apply Nat.Coprime.coprime_dvd_right three_dvd_prod_fermat
        --exact three_not_dvd_power_of_two
        --apply (Nat.coprime_sub_self_right _).mpr
        --apply Nat.Coprime.symm
        --apply Nat.Coprime.coprime_dvd_right three_dvd_prod_fermat
        --rw [Nat.coprime_sub_self_left]
        --trace_state
        --sorry
        --apply Nat.Coprime.coprime_dvd_left (k := 3) (n := 2^(2^e-1))
        --.   trace_state
        --    sorry
        --.   trace_state
        --    sorry
        -- - Nat.Coprime.coprime_dvd_left
        -- - Nat.coprime_sub_self_right 
        -- which implies 2^((2^e)-1) - 1 does not divide 3
        --rw [<-three_dvd_prod_fermat]
        --rw [<-three_not_dvd_power_of_two]
        --have prod_fermat
        --    : ∃ k n : Nat, 2^2^e - 1 = k*2^(n+1) + 1
        --    := by
        --        sorry
        --        apply Nat.pow_pow_add_primeFactors_one_lt 
        --have power_of_two
        --    : ∃ p : Nat, 2^(2^e - 1) = 2^p
        --    := by exact ⟨2^e - 1, rfl⟩
        --  IsPrimitiveRoot.pow_iff_coprime
        --rw [Finset.card_image_le]
        --rw [crcfield_univ]








-- junk
--
---- which we know is finite
--theorem num_sols_finite (f : CrcField w -> CrcField w)
--    ---------------------
--    : num_sols f <= 2^w
--    ---------------------
--    := by
--        -- expand num_sols
--        unfold num_sols
--        simp
--        -- universe = 2^w
--        have univ_eq_2w : @Set.univ.ncard (CrcField w) = 2^w
--            := by
--                simp
--                rw [GaloisField.card _ _ w_nonzero.out]
--        -- set is probably smaller than universe
--        have set_le_univ (s : Set (CrcField w))
--            : s.ncard <= @Set.univ.ncard (CrcField w)
--            := by
--                simp
--                apply Set.ncard_le_card
--        --have univ_is_finite
--        --    : Finite 
--        --rw [Set.ncard_le_card]
--        --linarith [set_le_univ, univ_eq_2w]
--        --apply set_le_univ
--        --simp univ_eq_2w
--        --trace_state
--        --sorry
--        -- set is probably smaller than universe
--        rw [<-univ_eq_2w]
--        simp
--        apply Set.ncard_le_card



-- haha please ignore these implies
--
---- proof noop is trivial
--theorem noop_trivial
--    : forall d_g g d_c : CrcField w,
--        d_g = delta id g d_c -> d_g = d_c
--    := by
--        intro d_g g d_c
--        -- assume d_g = delta id g d_c
--        intro h
--        unfold delta at h
--        -- simplify
--        --replace h
--        --    := calc d_g
--        --        _ = id (g + d_c) - id g := h
--        --        _ = g + d_c - g         := by apply id_eq
--        --        _ = d_c                 := by apply add_sub_cancel_left
--        simp at h
--        exact h
--
---- proof linear is trivial
---- theorem linear_trivial
--
---- proof cube is non-trivial
--theorem cube_nontrivial
--    : forall d_g g d_c : CrcField w,
--        d_g = delta cube g d_c -> d_g = (g^2)*d_c + g*(d_c^2) + d_c^3
--    := by
--        intro d_g g d_c
--        -- assume d_g = delta cubharTwo.two_eq_zero]
--        intro h
--        unfold delta at h
--        -- expand cube
--        unfold cube at h
--        ---- prove 3 = 1
--        --have h_3_eq_1 : (3 : CrcField w) = (1 : CrcField w)
--        --    := by calc (3 : CrcField w)
--        --        _ = (1 : CrcField w) + (2 : CrcField w) := by ring
--        --        _ = (1 : CrcField w)
--        --            := by simp [CharTwo.two_eq_zero]
--        ---- simplify
--        --replace h
--        --    := calc d_g
--        --        _ = (g + d_c)^3 - g^3                             := h
--        --        _ = (g + d_c)*(g + d_c)*(g + d_c) - g^3           := by ring
--        --        _ = (g^2 + 2*g*d_c + d_c^2)*(g + d_c) - g^3       := by ring
--        --        _ = (g^3 + 2*(g^2)*d_c + g*(d_c^2)
--        --            + (g^2)*d_c + 2*g*(d_c^2) + d_c^3) - g^3      := by ring
--        --        _ = (g^3 + 3*(g^2)*d_c + 3*g*(d_c^2) + d_c^3)
--        --            - g^3                                         := by ring
--        --        _ = 3*(g^2)*d_c + 3*g*d_c^2 + d_c^3               := by ring
--        --        _ = (g^2)*d_c + g*(d_c^2) + d_c^3
--        --            := by simp [h_3_eq_1]
--        -- simplify
--        replace h
--            := calc d_g
--                _ = (g + d_c)^3 - g^3
--                    := h
--                _ = (g^2)*d_c + g*(d_c^2) + d_c^3
--                        + 2*(g^2)*d_c + 2*g*d_c^2
--                    := by ring
--                _ = (g^2)*d_c + g*(d_c^2) + d_c^3
--                    := by simp [CharTwo.two_eq_zero]
--        exact h







--theorem three_is_one : (3 : CrcField w) = (1 : CrcField w)
--    := by calc (3 : CrcField w)
--        _ = (1 : CrcField w) := by rw [CharTwo.two_eq_zero]
--
------        calc at h
------            d_g = delta id g d_c
----        conv at h =>
----            rhs
----            calc g + id d_c - g
----                _ = id d_c := by apply add_sub_cancel_left
----                _ = d_c := by apply id_eq
----            trans
----            . apply add_sub_cancel_left
----            . apply id_eq
--        trace_state
----        trace_state
----        exact h
----        apply Eq.intro
----        apply add_sub_cancel_left at h
----        rw [id] at h
----        -- rw [add_sub_right_comm] at h
----        -- rw [eq_of_add_neg_eq_zero] at h
----        sorry
----        --apply eq_of_add_neg_eq_zero at h
----        -- simplify
----        --simp at h

--        intro d_g g d_c h
--        unfold delta at h
--        simp at h
--        trace_state
--        exact h


-- proof tau(x) = x^3 is optimal for g(x) in GF(2^((2^n)-1))
-- theorem g_optimal {x : 
--  := by sorry



