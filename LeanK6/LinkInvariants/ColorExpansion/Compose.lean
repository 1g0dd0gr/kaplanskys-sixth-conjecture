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

public import LeanK6.LinkInvariants.ColorExpansion.Fixed

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ColorExpansion
open LeanK6.Statements LeanK6.Statements.Links Ends Tangle
open Tints LinkPosition
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {C D V : Type} {π : C → D}
    {a b c d e : Ends D} {A B E F X Y Z : Ends C}

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open LeanK6.Ribbon Colors

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {δ : Fin n → ℕ} {N : D → ℕ}
    {ρ : J ≃ₐ[K] SplitAlg K δ} {P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K}
    (S : ∀ i, Summands ρ (P i))

variable {f : Tangle D a b} {g : Tangle D b c} {h : Tangle D c d}
    {i : Index S a} {j : Index S b} {k : Index S c} {m : Index S d}

def assemble (q : Σ j, Lift S f i j × Lift S g j k) : Lift S (f ≫ g) i k :=
  ⟨q.2.1.val ≫ q.2.2.val,.stack q.2.1.property q.2.2.property⟩

theorem assemble_bijective :
    Function.Bijective (assemble S (f:=f) (g:=g) (i:=i) (k:=k)) := by
  constructor
  · rintro ⟨j,p,q⟩ ⟨l,u,v⟩ e
    have w : p.val ≫ q.val = u.val ≫ v.val := congrArg Subtype.val e
    obtain ⟨y,a,b⟩ := Tangle.stack.inj w
    obtain rfl := distinct S _ y
    obtain rfl := Subtype.ext (a1:=p) (a2:=u) (eq_of_heq a)
    obtain rfl := Subtype.ext (a1:=q) (a2:=v) (eq_of_heq b)
    rfl
  rintro ⟨t,ht⟩
  obtain ⟨x,u,v,a,b,rfl⟩ := ht.stack_inv
  obtain ⟨j,rfl⟩ := complete S a.ends.2
  exact ⟨⟨j,⟨u,a⟩,⟨v,b⟩⟩,rfl⟩

def adjacent (q : Lift S f i j × Lift S h k m) :
    Lift S (f ⊠ h) (i,k) (j,m) :=
  ⟨q.1.val ⊠ q.2.val,.beside q.1.property q.2.property⟩

theorem adjacent_bijective :
    Function.Bijective (adjacent S (f:=f) (h:=h) (i:=i) (j:=j) (k:=k) (m:=m)) := by
  constructor
  · rintro ⟨p,q⟩ ⟨u,v⟩ e
    have w : p.val ⊠ q.val = u.val ⊠ v.val := congrArg Subtype.val e
    obtain ⟨a,b⟩ := Tangle.beside.inj w
    exact Prod.ext (Subtype.ext a) (Subtype.ext b)
  rintro ⟨t,ht⟩
  obtain ⟨_,_,_,_,u,v,a,b,p,q,r⟩ := ht.beside_inv
  obtain ⟨rfl,rfl⟩ := Ends.beside.inj p
  obtain ⟨rfl,rfl⟩ := Ends.beside.inj q
  cases r
  exact ⟨(⟨u,a⟩,⟨v,b⟩),rfl⟩

theorem enumerates_stack {x : ∀ j, Colorings (simple S a i) (simple S b j)}
    {y : ∀ j, Colorings (simple S b j) (simple S c k)}
    (u : ∀ j, Enumerates S f i j (x j)) (v : ∀ j, Enumerates S g j k (y j)) :
    Enumerates S (f ≫ g) i k (Colorings.stack (L:=choices S b) (mid:=simple S b) x y) := by
  choose A p using u
  choose B q using v
  let e := Equiv.sigmaCongrRight fun j => (A j).prodCongr (B j)
  exact ⟨e.trans (Equiv.ofBijective _ (assemble_bijective S)),fun z =>
    .stack (p z.1 z.2.1) (q z.1 z.2.2)⟩

theorem enumerates_beside {x : Colorings (simple S a i) (simple S b j)}
    {y : Colorings (simple S c k) (simple S d m)}
    (u : Enumerates S f i j x) (v : Enumerates S h k m y) :
    Enumerates S (f ⊠ h) (i,k) (j,m) (x.beside y) := by
  obtain ⟨A,p⟩ := u
  obtain ⟨B,q⟩ := v
  exact ⟨(A.prodCongr B).trans (Equiv.ofBijective _ (adjacent_bijective S)),fun z =>
    .beside (p z.1) (q z.2)⟩

end LeanK6.Divisibility.ColorExpansion
end

