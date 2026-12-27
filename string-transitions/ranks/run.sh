#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -std=c++17 -O3 -shared -fPIC cubes.cpp -o cubes.so
for n in 1 3 9 15 17 19 21 27 29 31 33 35 37 39 41 43 45 47 49 51 53 55 57; do
  case $n in
    1) python -B cert.py control_1.txt 1 9 2 ;;
    3|9|15|17|19|21) python -B cert.py control_$n.txt "$n" 11 4 ;;
    41|43) python -B cert.py control_$n.txt "$n" 13 4 ;;
    *) python -B cert.py control_$n.txt "$n" 11 2 ;;
  esac
done
