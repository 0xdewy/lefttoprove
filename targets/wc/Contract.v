From Stdlib Require Import List Strings.Byte.

Definition counts (input : list byte) : nat * nat :=
  (length (filter (Byte.eqb Byte.x0a) input), length input).

(* bound is the implementation's documented counter range: the proof covers
   inputs shorter than bound bytes. A submission instantiates it, for example
   with 2^32 for 32-bit counters. The rendered decimal fields are checked
   against the pinned reference by the fixtures. *)
Definition implements_counts (bound : nat) (run : list byte -> nat * nat -> Prop) : Prop :=
  forall input output,
    length input < bound -> (run input output <-> output = counts input).
