/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.TensorNorms.Filtrations.Coevaluation

@[expose] public section

/-!
# Exchanging the order of two refinements at a tensor insertion (§6.2)

At the special component of Ξ, the map F : V → Y records the chosen quotients
of the exterior space V. A pullback gives the next fiber. In one branch the
same subquotient can be formed in the opposite order. The other branches
keep the first order.
-/

noncomputable section
namespace LeanK6.Flag.TensorSlots
open LeanK6.Orthogonal LeanK6.Flag.TensorCut Module
open scoped TensorProduct

variable {K : Type} [Field K] {w : AddValuation K (WithTop ℝ)}
variable {Y : Type} [AddCommGroup Y] [Module K Y]

/-- Both orders of cutting a slot into four cells. On a mixed cell
we retain the larger determinant difference. -/
structure Swap (w : AddValuation K (WithTop ℝ)) (root : Packet w) where
  original : Packet w
  replacement : Packet w
  both : Packet w
  outside : Packet w
  oldQ : Packet w
  newQ : Packet w
  first : Packet.Refines root (({both} + {original}) + ({oldQ} + {outside}))
  second : Packet.Refines root (({both} + {newQ}) + ({replacement} + {outside}))
  opposite : newQ.mass - oldQ.mass = -(replacement.mass - original.mass)
  aligned : Packet.Aligned original replacement
  increase : original.mass ≤ replacement.mass

/-- On Tʲ the gain controls the change in the exterior quotient norm. -/
structure Exchange (w : AddValuation K (WithTop ℝ))
    (old new : Y → WithTop ℝ) (root : Packet w) extends Swap w root where
  charged : IsCell w old new (replacement.mass - original.mass)

section Square
variable {A B W Z J V R : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [AddCommGroup J] [Module K J] [AddCommGroup V] [Module K V]
    [AddCommGroup R] [Module K R]
    {i : A →ₗ[K] W} {k : B →ₗ[K] W}
    {p : W →ₗ[K] J} {j : Z →ₗ[K] J} {q : A →ₗ[K] Z}

/-- Linear lifting of an arbitrary exterior vector to a local representative. -/
theorem contract_onto (D : Square i k p j q) (hq : Function.Surjective q)
    (h : V →ₗ[K] W) (z : V →ₗ[K] Z) (hz : ∀ x, p (h x) = j (z x))
    (π : W →ₗ[K] R) (hπ : ∀ x, π (i x) = 0) :
    Function.Surjective (contract π h k) := by
  intro x
  obtain ⟨a,ha⟩ := hq (z x)
  obtain ⟨b,hb⟩ := (show h x - i a ∈ LinearMap.range k by
    rw [D.exact,LinearMap.mem_ker,map_sub,hz,D.square,ha,sub_self])
  exact ⟨⟨(x,b),(insertionSpace_mem π h k _).mpr (by
    change π (h x) = π (k b)
    rw [hb,map_sub,hπ,_root_.sub_zero])⟩,rfl⟩

end Square

local instance tpFinite {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K A] [FiniteDimensional K B] :
    FiniteDimensional K (A ⊗[K] B) :=
  Module.Finite.of_basis ((finBasis K A).tensorProduct (finBasis K B))

section Tensor
variable {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    {s : V → WithTop ℝ} {r : W → WithTop ℝ} {a : V ⊗[K] W → WithTop ℝ}
    (P : Submodule K V) (Q : Submodule K W)
    (balls : ScalarBalls w) (full : Function.Surjective w)
    {D : Type} [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {e : D → WithTop ℝ} {old : Y → WithTop ℝ}

theorem swap_increase (hs : IsNorm w s) (hr : IsNorm w r)
    {r' : (W ⧸ Q) → WithTop ℝ} (hr' : IsNorm w r')
    {b : (P ⊗[K] (W ⧸ Q)) → WithTop ℝ} (hb : IsNorm w b)
    (hbq : IsQuotient (outR Q P) (a ∘ subL P W) b)
    {d : (V ⊗[K] (W ⧸ Q)) → WithTop ℝ} (hd : IsNorm w d)
    (hdq : IsQuotient (outR Q V) a d) :
    (space balls full (hs.restrict P) hr' hb).mass ≤
      (space balls full (hs.restrict P) hr' (restrictL P balls full hs hd)).mass := by
  refine sub_le_sub ?_ le_rfl
  apply volume_mono balls full (restrictL P balls full hs hd) hb
  intro z
  obtain ⟨v,rfl,hv⟩ := (hbq z).2
  rw [← hv,Function.comp_apply,Function.comp_apply,← (square P Q balls full hs hr).square]
  exact hdq.le _

/-- The output norm for the two possible orders of refinement on the switched cell. -/
theorem exchange (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (h : D →ₗ[K] V ⊗[K] W)
    (hz : ∀ x, outR Q (V ⧸ P) (outL P W (h x)) = 0)
    (hi : Function.Injective ((outL P W).comp h))
    (he : IsNorm w e) (hin : Gain 0 e a h)
    (F : D →ₗ[K] Y) (ho : IsQuotient F e old) :
    ∃ new : Y → WithTop ℝ, IsNorm w new ∧
      IsQuotient (F.comp (contract (outL P W) h (subR Q V)))
        (a ∘ insertImage (outL P W) h (subR Q V)) new ∧
      Nonempty (Exchange w old new (space balls full hs hr ha)) := by
  obtain ⟨r',b,d,hr',hq,hb,hbq,hd,hdq⟩ := quotient_paths P Q balls full hs hr ha
  obtain ⟨z,hz'⟩ := lift_zero P Q balls full hs h hz
  have onto := contract_onto (square P Q balls full hs hr) hbq.surjective
    h z hz' (outL P W) (sub_zero P balls full hs)
  have emb := insertImage_injective (outL P W) h hi (injectiveR Q balls full hr)
  obtain ⟨new,hn,hnq⟩ := (ha.pullback _ emb).quotient balls full
    (F.comp (contract (outL P W) h (subR Q V))) (ho.surjective.comp onto)
  obtain ⟨s',hs',hps⟩ := hs.quotient balls full _ P.mkQ_surjective
  obtain ⟨x,hx,hxq⟩ := ha.quotient balls full _ (surjectiveL (W := W) P balls full hs)
  obtain ⟨y,hy,hyq⟩ := hd.quotient balls full _ (surjectiveL (W := W ⧸ Q) P balls full hs)
  obtain ⟨newQ,first,second,opposite⟩ :=
    grid P Q balls full hs hr ha hr' hq hb hbq hd hdq hs' hps hx hxq hy hyq
  exact ⟨new,hn,hnq,⟨{
    original := space balls full (hs.restrict P) hr' hb
    replacement := space balls full (hs.restrict P) hr' (restrictL P balls full hs hd)
    both := space balls full (hs.restrict P) (hr.restrict Q)
      (restrictR Q balls full hr (restrictL P balls full hs ha))
    outside := space balls full hs' hr' hy
    oldQ := space balls full hs' (hr.restrict Q) (restrictR Q balls full hr hx)
    newQ := newQ
    first := first
    second := second
    opposite := opposite
    aligned := aligned balls full (hs.restrict P) hr' hb (restrictL P balls full hs hd)
    increase := swap_increase P Q balls full hs hr hr' hb hbq hd hdq
    charged := cell_zero P Q balls full hs hr ha hr' hb hbq hd hdq h hz hi he hin F ho hnq
  }⟩⟩

end Tensor

section Concrete
variable {L R P B : Type} [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R]
    [FiniteDimensional K L] [FiniteDimensional K R]
    [Fintype P] [DecidableEq P] [Fintype B] [DecidableEq B] [Nonempty B]
    {q : Matrix B P K} {g : Matrix P B K}
    {s : L ⊗[K] (P → K) → WithTop ℝ} {r : (P → K) ⊗[K] R → WithTop ℝ}
    {a : (L ⊗[K] (P → K)) ⊗[K] ((P → K) ⊗[K] R) → WithTop ℝ}
    {e : L ⊗[K] R → WithTop ℝ} {old : Y → WithTop ℝ}

abbrev ins (K P L R : Type) [Field K] [Fintype P] [DecidableEq P]
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  Coev.insert (Coev.dualModel K P) (Pi.basisFun K P) L R

abbrev leftOut (q : Matrix B P K) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  outL (Coev.k q.mulVecLin L) ((P → K) ⊗[K] R)

abbrev rightIn (q : Matrix B P K) (L R : Type)
    [AddCommGroup L] [Module K L] [AddCommGroup R] [Module K R] :=
  subR (Coev.s (Coev.dualModel K P) (Coev.dualModel K B) q.mulVecLin R) (L ⊗[K] (P → K))

/-- Insertion over the quotient q with arbitrary exterior factors L and R. -/
theorem matrix_exchange (balls : ScalarBalls w) (full : Function.Surjective w)
    (hg : q * g = 1)
    (hs : IsNorm w s) (hr : IsNorm w r) (ha : IsNorm w a)
    (he : IsNorm w e) (hin : Gain 0 e a (ins K P L R))
    (F : L ⊗[K] R →ₗ[K] Y) (ho : IsQuotient F e old) :
    ∃ new : Y → WithTop ℝ, IsNorm w new ∧
      IsQuotient (F.comp (contract (leftOut q L R) (ins K P L R) (rightIn q L R)))
        (a ∘ insertImage (leftOut q L R) (ins K P L R) (rightIn q L R)) new ∧
      Nonempty (Exchange w old new (space balls full hs hr ha)) := by
  have hc := Coev.matrix_conditions (L := L) (R := R) hg
  exact exchange _ _ balls full hs hr ha _ hc.1 hc.2 he hin F ho

end Concrete
end LeanK6.Flag.TensorSlots
