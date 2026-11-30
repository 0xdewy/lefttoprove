From Stdlib Require Import List Strings.Byte.

Definition counts (input : list byte) : nat * nat :=
  (length (filter (Byte.eqb Byte.x0a) input), length input).

(* The CLI proof relates the two rendered decimal fields to this result. *)
Definition implements_counts (run : list byte -> nat * nat -> Prop) : Prop :=
  forall input output, run input output <-> output = counts input.
