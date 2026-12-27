#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -std=c++17 -O3 -shared -fPIC cubes.cpp -o cubes.so
python cert.py v283.txt .512283 bern 12 8
